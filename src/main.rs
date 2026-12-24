use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::{Read, Write};
use std::num::{NonZeroU64, NonZeroUsize};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, PoisonError};
use std::time::Duration;

use clap::{Parser, Subcommand, ValueEnum};
use leankeel::adapter::Execution;
use leankeel::{Change, Diagnostic, Failure, FixSupport, Level, Policy, Session, trace};
use serde::Deserialize;
use serde_json::{Value, json};

#[derive(Clone, Copy, PartialEq, ValueEnum)]
enum Output {
    Json,
    Text,
    Table,
}

#[derive(Parser)]
#[command(
    version,
    about = "Lint Lean 4 source and apply Lean's suggested fixes, verifying each change"
)]
struct Cli {
    #[arg(long, global = true, value_enum, default_value = "json")]
    output: Output,
    /// Print trace messages to stderr.
    #[arg(long, global = true, overrides_with = "no_debug")]
    debug: bool,
    /// Disable trace messages to stderr.
    #[arg(long, global = true, overrides_with = "debug")]
    no_debug: bool,
    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Check and fix Lean source.
    Source {
        #[command(subcommand)]
        command: Source,
    },
    /// Inspect the rules.
    Rule {
        #[command(subcommand)]
        command: RuleCommand,
    },
}

#[derive(Subcommand)]
enum Source {
    /// Report the diagnostics of the input (exit 254 when one is denied).
    CheckSource(Options),
    /// Apply the fixes of the selected rules and keep each change that verifies.
    FixSource {
        #[command(flatten)]
        options: Options,
        #[command(flatten)]
        fix: FixOptions,
    },
}

#[derive(Subcommand)]
enum RuleCommand {
    /// List the rules with a built-in level or fix.
    ListRules,
}

#[derive(clap::Args)]
#[group(required = true, multiple = false)]
struct Input {
    /// A UTF-8 Lean file.
    #[arg(long)]
    file: Option<PathBuf>,
    /// Literal source text, or `file://PATH` (`file:///dev/stdin` reads stdin).
    #[arg(long, allow_hyphen_values = true)]
    source: Option<String>,
    /// Files and directories; directories are searched for `.lean` files.
    #[arg(long, num_args = 1..)]
    paths: Option<Vec<PathBuf>>,
}

#[derive(clap::Args)]
struct Options {
    #[command(flatten)]
    input: Input,
    /// Lake project to load imports from (default: found upward from the input).
    #[arg(long)]
    project_dir: Option<PathBuf>,
    /// Do not look for a Lake project; elaborate with Lean's own modules only.
    #[arg(long, conflicts_with = "project_dir")]
    no_project: bool,
    /// Configuration file (default: leankeel.toml found upward from the input).
    #[arg(long)]
    config: Option<PathBuf>,
    /// Report diagnostics whose level is `allow` too.
    #[arg(long, overrides_with = "no_show_allowed")]
    show_allowed: bool,
    /// Leave out diagnostics whose level is `allow`.
    #[arg(long, overrides_with = "show_allowed")]
    no_show_allowed: bool,
    /// Longest time for one Lake command or one elaboration (default: `timeout` in
    /// leankeel.toml, otherwise no limit).
    #[arg(long, value_name = "SECONDS")]
    timeout: Option<NonZeroU64>,
    /// Number of files of --paths to process at the same time.
    #[arg(long, value_name = "N", default_value = "1")]
    jobs: NonZeroUsize,
    /// Elaborate every candidate in a fresh process instead of reusing the imported modules.
    #[arg(long, overrides_with = "no_isolate")]
    isolate: bool,
    /// Reuse the imported modules between the elaborations of one input.
    #[arg(long, overrides_with = "isolate")]
    no_isolate: bool,
}

#[derive(clap::Args)]
struct FixOptions {
    /// Exit 254 if a verified fix would change the input, without writing it.
    #[arg(long, overrides_with = "no_check")]
    check: bool,
    /// Do not exit 254 merely because a verified fix would change the input.
    #[arg(long, overrides_with = "check")]
    no_check: bool,
    /// Write fixed text back to --file or --paths.
    #[arg(long, overrides_with = "no_write")]
    write: bool,
    /// Do not write fixed text back to disk.
    #[arg(long, overrides_with = "write")]
    no_write: bool,
    /// Rules whose fixes are applied (default: `fix.rules` in leankeel.toml, otherwise the
    /// rules that `rule list-rules` marks `default`).
    #[arg(long, num_args = 1..)]
    rules: Option<Vec<String>>,
    /// Stop after this many rounds of fixes and keep the verified ones (default: no limit).
    #[arg(long, value_name = "N")]
    max_rounds: Option<NonZeroUsize>,
}

#[derive(Clone, Default, Deserialize)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
struct FixConfig {
    rules: Option<Vec<String>>,
}

#[derive(Clone, Default, Deserialize)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
struct AxiomsConfig {
    allow: Option<Vec<String>>,
}

#[derive(Clone, Default, Deserialize)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
struct Config {
    #[serde(default)]
    rules: BTreeMap<String, Level>,
    #[serde(default)]
    fix: FixConfig,
    #[serde(default)]
    axioms: AxiomsConfig,
    timeout: Option<NonZeroU64>,
    #[serde(default)]
    lean_options: BTreeMap<String, toml::Value>,
}

struct Report {
    path: Option<PathBuf>,
    original: String,
    source: String,
    applied: Vec<Change>,
    rejected: Vec<Change>,
    diagnostics: Vec<Diagnostic>,
    fixable: usize,
    show_allowed: bool,
}

impl Report {
    fn reported(&self) -> Vec<&Diagnostic> {
        self.diagnostics
            .iter()
            .filter(|d| self.show_allowed || d.level != Level::Allow)
            .collect()
    }

    fn count(&self, level: Level) -> usize {
        self.diagnostics.iter().filter(|d| d.level == level).count()
    }

    fn changed(&self) -> bool {
        self.source != self.original
    }

    fn exit_code(&self, check: bool) -> i32 {
        if check && self.changed() {
            254
        } else {
            leankeel::exit_code(&self.diagnostics)
        }
    }
}

fn find_upward_canonical(start: &Path, names: &[&str]) -> Option<PathBuf> {
    start
        .ancestors()
        .find(|p| names.iter().any(|n| p.join(n).is_file()))
        .map(Path::to_owned)
}

#[cfg(unix)]
fn same_file_system(a: &Path, b: &Path) -> bool {
    use std::os::unix::fs::MetadataExt;
    match (std::fs::metadata(a), std::fs::metadata(b)) {
        (Ok(a), Ok(b)) => a.dev() == b.dev(),
        _ => false,
    }
}

#[cfg(not(unix))]
fn same_file_system(_: &Path, _: &Path) -> bool {
    true
}

/// The nearest Lake project at or above `start`, without leaving the Git repository or the file
/// system of `start`: evaluating a Lake project runs its code.
fn find_project(start: &Path) -> Option<PathBuf> {
    for dir in start.ancestors() {
        if ["lakefile.toml", "lakefile.lean"]
            .iter()
            .any(|name| dir.join(name).is_file())
        {
            return Some(dir.to_owned());
        }
        let boundary = dir.join(".git").symlink_metadata().is_ok()
            || dir
                .parent()
                .is_some_and(|parent| !same_file_system(dir, parent));
        if boundary {
            trace(|| format!("no Lake project up to {}", dir.display()));
            return None;
        }
    }
    None
}

type PreparedConfig = (Config, serde_json::Map<String, Value>);

fn parse_config_file(path: &Path) -> Result<PreparedConfig, String> {
    let invalid = |e: &dyn std::fmt::Display| format!("{}: {e}", path.display());
    let text = std::fs::read_to_string(path).map_err(|e| invalid(&e))?;
    let config: Config = toml::from_str(&text).map_err(|e| invalid(&e))?;
    let options = lean_options(&config).map_err(|f| f.message().to_owned())?;
    for name in config.rules.keys().chain(config.fix.rules.iter().flatten()) {
        leankeel::check_rule_name(name).map_err(|f| invalid(&f.message()))?;
    }
    Ok((config, options))
}

#[derive(Default)]
struct DiscoveryCache {
    explicit_config: Option<PreparedConfig>,
    configs_by_dir: HashMap<PathBuf, Result<PreparedConfig, String>>,
    configs_by_file: HashMap<PathBuf, Result<PreparedConfig, String>>,
    projects_by_dir: HashMap<PathBuf, Option<PathBuf>>,
    warned: HashSet<String>,
}

impl DiscoveryCache {
    fn new(opts: &Options) -> Result<Self, Failure> {
        if let Some(project) = &opts.project_dir {
            leankeel::adapter::validate_project_dir(project)?;
        }
        let explicit_config = match &opts.config {
            Some(path) => Some(parse_config_file(path).map_err(Failure::Input)?),
            None => None,
        };
        Ok(Self {
            explicit_config,
            ..Self::default()
        })
    }

    fn resolve(
        &mut self,
        opts: &Options,
        start: &Path,
    ) -> Result<(PreparedConfig, Option<PathBuf>), Failure> {
        let canonical = std::fs::canonicalize(start).ok();
        let config = if let Some(explicit) = &self.explicit_config {
            explicit.clone()
        } else if let Some(dir) = &canonical {
            if let Some(cached) = self.configs_by_dir.get(dir) {
                cached.clone().map_err(Failure::Input)?
            } else {
                let loaded = match find_upward_canonical(dir, &["leankeel.toml"]) {
                    Some(found) => {
                        let file = found.join("leankeel.toml");
                        self.configs_by_file
                            .entry(file.clone())
                            .or_insert_with(|| parse_config_file(&file))
                            .clone()
                    }
                    None => Ok((Config::default(), serde_json::Map::new())),
                };
                self.configs_by_dir.insert(dir.clone(), loaded.clone());
                loaded.map_err(Failure::Input)?
            }
        } else {
            (Config::default(), serde_json::Map::new())
        };
        let project = match &opts.project_dir {
            Some(project) => Some(project.clone()),
            None if opts.no_project => None,
            None => canonical.and_then(|dir| {
                self.projects_by_dir
                    .entry(dir)
                    .or_insert_with_key(|dir| find_project(dir))
                    .clone()
            }),
        };
        Ok((config, project))
    }

    fn warn(&mut self, warning: String) {
        if !self.warned.contains(&warning) {
            writeln_stderr(&format!("warning: {warning}"));
            self.warned.insert(warning);
        }
    }
}

fn lean_options(config: &Config) -> Result<serde_json::Map<String, Value>, Failure> {
    config
        .lean_options
        .iter()
        .map(|(name, value)| {
            let value = match value {
                toml::Value::Boolean(b) => json!(b),
                toml::Value::String(s) => json!(s),
                toml::Value::Integer(n) if *n >= 0 => json!(n),
                _ => {
                    return Err(Failure::Input(format!(
                        "lean-options.{name}: expected a boolean, a string or a natural number"
                    )));
                }
            };
            Ok((name.clone(), value))
        })
        .collect()
}

fn process(
    opts: &Options,
    fix: Option<&FixOptions>,
    cache: &Mutex<DiscoveryCache>,
    source: String,
    path: Option<&Path>,
) -> Result<Report, Failure> {
    let start = path
        .and_then(Path::parent)
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let (session, policy) = {
        let mut cache = cache.lock().unwrap_or_else(PoisonError::into_inner);
        let ((config, options), project) = cache.resolve(opts, start)?;
        let settings: Vec<_> = config.rules.into_iter().collect();
        let fix_rules = fix.and_then(|fix| fix.rules.clone()).or(config.fix.rules);
        let applied_rules = fix_rules.as_deref().filter(|_| fix.is_some());
        for warning in leankeel::ineffective_settings(
            &settings,
            applied_rules.unwrap_or_default(),
            config.axioms.allow.is_some(),
        ) {
            cache.warn(warning);
        }
        drop(cache);
        let execution = Execution {
            timeout: opts
                .timeout
                .or(config.timeout)
                .map(|seconds| Duration::from_secs(seconds.get())),
            isolate: opts.isolate,
        };
        let mut policy = Policy::new(settings, fix_rules);
        if let Some(allowed) = config.axioms.allow {
            policy.allowed_axioms = allowed;
        }
        let session = Session::new(path, &source, project, options, execution)?;
        (session, policy)
    };
    let (fixed, applied, rejected, diagnostics) = match fix {
        None => (
            source.clone(),
            Vec::new(),
            Vec::new(),
            session.analyze(&source, &policy)?,
        ),
        Some(fix) => {
            let max_rounds = fix.max_rounds.map(NonZeroUsize::get);
            let fixed = leankeel::fix(&session, &source, &policy, max_rounds)?;
            if fixed.exhausted {
                let name = path.map_or("<input>".into(), |p| p.display().to_string());
                writeln_stderr(&format!(
                    "warning: {name}: --max-rounds stopped before every fix was tried"
                ));
            }
            (
                fixed.source,
                fixed.applied,
                fixed.rejected,
                fixed.diagnostics,
            )
        }
    };
    let fixable = diagnostics
        .iter()
        .filter(|d| policy.fixes(d) && !d.fixes.is_empty())
        .count();
    Ok(Report {
        path: path.map(Path::to_owned),
        original: source,
        source: fixed,
        applied,
        rejected,
        diagnostics,
        fixable,
        show_allowed: opts.show_allowed,
    })
}

struct TempFileGuard {
    path: Option<PathBuf>,
}

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        if let Some(path) = &self.path {
            let _ = std::fs::remove_file(path);
        }
    }
}

fn write_atomic(path: &Path, expected_original: &str, content: &str) -> Result<(), Failure> {
    static NEXT_TEMP_ID: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let invalid = |e: &dyn std::fmt::Display| Failure::Input(format!("{}: {e}", path.display()));
    let target = std::fs::canonicalize(path).map_err(|e| invalid(&e))?;
    let permissions = std::fs::metadata(&target)
        .map_err(|e| invalid(&e))?
        .permissions();
    let current = std::fs::read_to_string(&target).map_err(|e| invalid(&e))?;
    if current != expected_original {
        return Err(Failure::Input(format!(
            "{}: file changed on disk during analysis; refusing to overwrite",
            path.display()
        )));
    }
    let parent = target
        .parent()
        .ok_or_else(|| invalid(&"missing parent directory"))?;
    let raw_base = target
        .file_name()
        .map(|name| name.to_string_lossy())
        .unwrap_or_default();
    let base_end = raw_base
        .char_indices()
        .map(|(i, c)| i + c.len_utf8())
        .take_while(|&len| len <= 64)
        .last()
        .unwrap_or(0);
    let base = &raw_base[..base_end];
    let pid = std::process::id();
    let (mut temp_file, temp_path) = loop {
        let seq = NEXT_TEMP_ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let candidate = parent.join(format!(".leankeel-{base}-{pid}-{seq}.tmp"));
        match std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(file) => break (file, candidate),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(invalid(&e)),
        }
    };
    let mut guard = TempFileGuard {
        path: Some(temp_path),
    };
    temp_file
        .write_all(content.as_bytes())
        .map_err(|e| invalid(&e))?;
    temp_file
        .set_permissions(permissions)
        .map_err(|e| invalid(&e))?;
    temp_file.sync_all().map_err(|e| invalid(&e))?;
    drop(temp_file);
    let temp_path = guard.path.as_ref().expect("temp path is active");
    std::fs::rename(temp_path, &target).map_err(|e| invalid(&e))?;
    guard.path = None;
    if let Ok(dir) = std::fs::File::open(parent) {
        let _ = dir.sync_all();
    }
    Ok(())
}

fn process_file(
    opts: &Options,
    fix: Option<&FixOptions>,
    cache: &Mutex<DiscoveryCache>,
    path: &Path,
) -> Result<Report, Failure> {
    let source = std::fs::read_to_string(path)
        .map_err(|e| Failure::Input(format!("{}: {e}", path.display())))?;
    let report = process(opts, fix, cache, source, Some(path))?;
    if fix.is_some_and(|fix| fix.write) && report.changed() {
        write_atomic(path, &report.original, &report.source)?;
    }
    Ok(report)
}

/// Runs `work` on every item with `jobs` threads and returns the results in the order of items.
fn parallel<T: Send, R: Send>(
    items: Vec<T>,
    jobs: NonZeroUsize,
    work: impl Fn(T) -> R + Sync,
) -> Vec<R> {
    let threads = jobs.get().min(items.len());
    let queue = Mutex::new(items.into_iter().enumerate());
    let mut results: Vec<(usize, R)> = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                scope.spawn(|| {
                    let next = || queue.lock().unwrap_or_else(PoisonError::into_inner).next();
                    let mut done = Vec::new();
                    while let Some((index, item)) = next() {
                        done.push((index, work(item)));
                    }
                    done
                })
            })
            .collect();
        workers
            .into_iter()
            .flat_map(|worker| {
                worker
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
            .collect()
    });
    results.sort_by_key(|(index, _)| *index);
    results.into_iter().map(|(_, result)| result).collect()
}

type PathResult<T> = (PathBuf, Result<T, Failure>);

fn lean_files(paths: &[PathBuf]) -> Vec<PathResult<()>> {
    fn walk(path: &Path, files: &mut Vec<PathResult<()>>) -> std::io::Result<()> {
        let mut entries: Vec<_> = std::fs::read_dir(path)?.collect::<Result<_, _>>()?;
        entries.sort_by_key(|entry| entry.file_name());
        for entry in entries {
            if entry.file_name().to_string_lossy().starts_with('.') {
                continue;
            }
            let path = entry.path();
            match entry.file_type() {
                Ok(kind) if kind.is_dir() => {
                    if let Err(error) = walk(&path, files) {
                        files.push((path, Err(Failure::Input(error.to_string()))));
                    }
                }
                Ok(kind) if kind.is_file() && path.extension().is_some_and(|e| e == "lean") => {
                    files.push((path, Ok(())));
                }
                Ok(kind) if kind.is_symlink() => {
                    trace(|| format!("skipping symlink {}", path.display()));
                }
                Ok(_) => {}
                Err(error) => files.push((path, Err(Failure::Input(error.to_string())))),
            }
        }
        Ok(())
    }

    let mut files = Vec::new();
    for path in paths {
        let found = std::fs::metadata(path).and_then(|kind| {
            if kind.is_dir() {
                walk(path, &mut files)
            } else if kind.is_file() {
                files.push((path.clone(), Ok(())));
                Ok(())
            } else {
                Err(std::io::Error::other("not a regular file or directory"))
            }
        });
        if let Err(error) = found {
            files.push((path.clone(), Err(Failure::Input(error.to_string()))));
        }
    }

    let mut seen = HashSet::new();
    files.retain_mut(|(path, result)| {
        if result.is_ok() {
            match std::fs::canonicalize(&*path) {
                Ok(canonical) => return seen.insert(canonical),
                Err(error) => *result = Err(Failure::Input(error.to_string())),
            }
        }
        true
    });
    files
}

fn summary<'a>(reports: impl Iterator<Item = &'a Report>) -> Value {
    let (mut deny, mut warn, mut fixable, mut applied, mut rejected) = (0, 0, 0, 0, 0);
    for report in reports {
        deny += report.count(Level::Deny);
        warn += report.count(Level::Warn);
        fixable += report.fixable;
        applied += report.applied.len();
        rejected += report.rejected.len();
    }
    json!({"Deny": deny, "Warn": warn, "Fixable": fixable, "Applied": applied, "Rejected": rejected})
}

fn error_json(failure: &Failure) -> Value {
    json!({"Error": failure.message(), "Kind": failure.kind()})
}

fn report_json(report: &Report, fix: bool, with_source: bool) -> Value {
    let mut value = json!({ "Diagnostics": report.reported() });
    if let Some(path) = &report.path {
        value["Path"] = json!(path.display().to_string());
    }
    if fix {
        value["Changed"] = json!(report.changed());
        value["Applied"] = json!(report.applied);
        value["Rejected"] = json!(report.rejected);
        if with_source {
            value["Source"] = json!(report.source);
        }
    }
    value
}

fn headline(text: &str) -> String {
    let paragraph = text.split("\n\n").next().unwrap_or_default();
    paragraph.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn diagnostic_lines(report: &Report) -> Vec<String> {
    let name = report
        .path
        .as_ref()
        .map_or("<input>".into(), |p| p.display().to_string());
    report
        .reported()
        .iter()
        .map(|d| {
            format!(
                "{name}:{}:{}: {} [{}] {}",
                d.range.start.line,
                d.range.start.column,
                d.level.name(),
                d.rule,
                headline(&d.text)
            )
        })
        .collect()
}

enum StdoutError {
    BrokenPipe,
    Failure(Failure),
}

fn write_stdout(bytes: &[u8]) -> Result<(), StdoutError> {
    let mut stdout = std::io::stdout().lock();
    match stdout.write_all(bytes).and_then(|()| stdout.flush()) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::BrokenPipe => Err(StdoutError::BrokenPipe),
        Err(e) => Err(StdoutError::Failure(Failure::Internal(e.to_string()))),
    }
}

fn writeln_stdout(line: &str) -> Result<(), StdoutError> {
    let mut stdout = std::io::stdout().lock();
    let result = stdout
        .write_all(line.as_bytes())
        .and_then(|()| stdout.write_all(b"\n"))
        .and_then(|()| stdout.flush());
    match result {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::BrokenPipe => Err(StdoutError::BrokenPipe),
        Err(e) => Err(StdoutError::Failure(Failure::Internal(e.to_string()))),
    }
}

fn writeln_stderr(line: &str) {
    let _ = writeln!(std::io::stderr(), "{line}");
}

fn summary_table<'a>(reports: impl Iterator<Item = &'a Report>) -> Result<(), StdoutError> {
    writeln_stdout("Deny\tWarn\tApplied\tRejected\tPath")?;
    for report in reports {
        writeln_stdout(&format!(
            "{}\t{}\t{}\t{}\t{}",
            report.count(Level::Deny),
            report.count(Level::Warn),
            report.applied.len(),
            report.rejected.len(),
            report
                .path
                .as_ref()
                .map_or("<input>".into(), |p| p.display().to_string())
        ))?;
    }
    Ok(())
}

fn print_reports(
    output: Output,
    fix: bool,
    files: &[PathResult<Report>],
) -> Result<(), StdoutError> {
    let reports = || files.iter().filter_map(|(_, result)| result.as_ref().ok());
    match output {
        Output::Json => {
            let results: Vec<Value> = files
                .iter()
                .map(|(path, result)| match result {
                    Ok(report) => report_json(report, fix, false),
                    Err(error) => {
                        let mut value = error_json(error);
                        value["Path"] = json!(path.display().to_string());
                        value
                    }
                })
                .collect();
            writeln_stdout(&json!({"Files": results, "Summary": summary(reports())}).to_string())?;
        }
        Output::Text => {
            for report in reports() {
                for line in diagnostic_lines(report) {
                    writeln_stdout(&line)?;
                }
            }
        }
        Output::Table => summary_table(reports())?,
    }
    let mut seen_shared_errors = HashSet::new();
    for (path, result) in files {
        if let Err(error) = result {
            let msg = error.message();
            if msg.contains("leankeel.toml:") || msg.starts_with("lean-options.") {
                if seen_shared_errors.insert(msg) {
                    writeln_stderr(msg);
                }
            } else {
                writeln_stderr(&format!("{}: {msg}", path.display()));
            }
        }
    }
    Ok(())
}

fn print_report(
    output: Output,
    fix: Option<&FixOptions>,
    report: &Report,
) -> Result<(), StdoutError> {
    match output {
        Output::Json => {
            let mut value = report_json(report, fix.is_some(), true);
            value["Summary"] = summary(std::iter::once(report));
            writeln_stdout(&value.to_string())?;
        }
        Output::Text if fix.is_some_and(|fix| !fix.write) => {
            write_stdout(report.source.as_bytes())?;
            for line in diagnostic_lines(report) {
                writeln_stderr(&line);
            }
        }
        Output::Text => {
            for line in diagnostic_lines(report) {
                writeln_stdout(&line)?;
            }
        }
        Output::Table => {
            writeln_stdout("Level\tRule\tLine\tColumn\tFixes\tMessage")?;
            for d in report.reported() {
                writeln_stdout(&format!(
                    "{}\t{}\t{}\t{}\t{}\t{}",
                    d.level.name(),
                    d.rule,
                    d.range.start.line,
                    d.range.start.column,
                    d.fixes.len(),
                    headline(&d.text)
                ))?;
            }
            if fix.is_some() {
                writeln_stdout("")?;
                summary_table(std::iter::once(report))?;
            }
        }
    }
    Ok(())
}

fn list_rules(output: Output) -> Result<(), StdoutError> {
    let fix = |support: FixSupport| match support {
        FixSupport::Default => "default",
        FixSupport::OptIn => "opt-in",
        FixSupport::None => "none",
    };
    match output {
        Output::Json => {
            let rules: Vec<Value> = leankeel::RULES
                .iter()
                .map(|rule| {
                    json!({
                        "Rule": rule.id,
                        "LeanOption": rule.option,
                        "DefaultLevel": rule.default,
                        "Fix": fix(rule.fix),
                        "Summary": rule.summary,
                    })
                })
                .collect();
            writeln_stdout(&json!({ "Rules": rules }).to_string())?;
        }
        Output::Text | Output::Table => {
            if matches!(output, Output::Table) {
                writeln_stdout("Rule\tDefaultLevel\tFix\tLeanOption\tSummary")?;
            }
            for rule in leankeel::RULES {
                writeln_stdout(&format!(
                    "{}\t{}\t{}\t{}\t{}",
                    rule.id,
                    rule.default.name(),
                    fix(rule.fix),
                    rule.option.unwrap_or("-"),
                    rule.summary
                ))?;
            }
        }
    }
    Ok(())
}

fn read_source(value: &str) -> Result<String, Failure> {
    if value == "file:///dev/stdin" {
        let mut data = String::new();
        std::io::stdin()
            .read_to_string(&mut data)
            .map_err(|e| Failure::Input(e.to_string()))?;
        Ok(data)
    } else if let Some(path) = value.strip_prefix("file://") {
        std::fs::read_to_string(path).map_err(|e| Failure::Input(format!("{path}: {e}")))
    } else {
        Ok(value.to_owned())
    }
}

fn run(cli: Cli) -> Result<i32, Failure> {
    leankeel::set_debug(cli.debug);
    let command = match cli.command {
        Commands::Rule {
            command: RuleCommand::ListRules,
        } => {
            return match list_rules(cli.output) {
                Ok(()) | Err(StdoutError::BrokenPipe) => Ok(0),
                Err(StdoutError::Failure(failure)) => Err(failure),
            };
        }
        Commands::Source { command } => command,
    };
    let (opts, fix) = match command {
        Source::CheckSource(opts) => (opts, None),
        Source::FixSource { options, fix } => (options, Some(fix)),
    };
    if let Some(fix) = &fix {
        if fix.write && fix.check {
            return Err(Failure::Usage("--check cannot be used with --write".into()));
        }
        if fix.write && opts.input.source.is_some() {
            return Err(Failure::Usage(
                "--write requires fix-source with --file or --paths".into(),
            ));
        }
        if opts.input.paths.is_some() && !fix.write && !fix.check {
            return Err(Failure::Usage(
                "fix-source --paths requires --write or --check".into(),
            ));
        }
        for name in fix.rules.iter().flatten() {
            leankeel::check_rule_name(name)?;
        }
    }
    let cache = Mutex::new(DiscoveryCache::new(&opts)?);
    let check = fix.as_ref().is_some_and(|fix| fix.check);
    if let Some(paths) = &opts.input.paths {
        let discovered = lean_files(paths);
        if discovered.is_empty() {
            trace(|| "no .lean files found under --paths".into());
        }
        let files = parallel(discovered, opts.jobs, |(path, found)| {
            let result = found.and_then(|()| process_file(&opts, fix.as_ref(), &cache, &path));
            (path, result)
        });
        match print_reports(cli.output, fix.is_some(), &files) {
            Ok(()) => {}
            Err(StdoutError::BrokenPipe) => return Ok(0),
            Err(StdoutError::Failure(failure)) => return Err(failure),
        }
        return Ok(files
            .iter()
            .map(|(_, result)| match result {
                Ok(report) => report.exit_code(check),
                Err(failure) => failure.exit_code(),
            })
            .max()
            .unwrap_or(0));
    }
    let report = match &opts.input.file {
        Some(path) => process_file(&opts, fix.as_ref(), &cache, path)?,
        None => {
            let source = read_source(opts.input.source.as_deref().unwrap_or_default())?;
            process(&opts, fix.as_ref(), &cache, source, None)?
        }
    };
    match print_report(cli.output, fix.as_ref(), &report) {
        Ok(()) => Ok(report.exit_code(check)),
        Err(StdoutError::BrokenPipe) => Ok(0),
        Err(StdoutError::Failure(failure)) => Err(failure),
    }
}

/// The output format of a command line that does not parse.
fn requested_output(args: impl Iterator<Item = std::ffi::OsString>) -> Output {
    let mut output = Output::Json;
    let mut args = args.map(|arg| arg.to_string_lossy().into_owned());
    while let Some(arg) = args.next() {
        let value = if arg == "--output" {
            args.next()
        } else {
            arg.strip_prefix("--output=").map(str::to_owned)
        };
        if let Some(value) = value.and_then(|value| Output::from_str(&value, false).ok()) {
            output = value;
        }
    }
    output
}

fn fail(output: Output, failure: &Failure) -> ! {
    if output == Output::Json {
        let _ = writeln_stdout(&error_json(failure).to_string());
    }
    std::process::exit(failure.exit_code());
}

fn main() {
    let cli = Cli::try_parse().unwrap_or_else(|e| {
        let _ = e.print();
        if matches!(
            e.kind(),
            clap::error::ErrorKind::DisplayHelp | clap::error::ErrorKind::DisplayVersion
        ) {
            std::process::exit(0);
        }
        let text = e.render().to_string();
        let message = match e.kind() {
            clap::error::ErrorKind::DisplayHelpOnMissingArgumentOrSubcommand => {
                "a subcommand is required"
            }
            _ => text.trim().trim_start_matches("error: "),
        };
        let output = requested_output(std::env::args_os().skip(1));
        fail(output, &Failure::Usage(message.into()))
    });
    let output = cli.output;
    match run(cli) {
        Ok(code) => std::process::exit(code),
        Err(failure) => {
            writeln_stderr(failure.message());
            fail(output, &failure)
        }
    }
}
