use std::collections::HashMap;
use std::ffi::OsString;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, ExitStatus, Output, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::sync::{Arc, LazyLock, Mutex, MutexGuard};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use serde::Deserialize;
use serde::de::IgnoredAny;
use serde_json::{Map, Value, json};

use crate::{Failure, trace};

const ADAPTER_NAME: &str = "leankeel-adapter";
const ADAPTER_SOURCE: &str = include_str!("../native/Main.lean");
const ADAPTER_LAKEFILE: &str = include_str!("../native/lakefile.toml");

/// How child processes run.
#[derive(Clone, Copy, Debug, Default)]
pub struct Execution {
    /// The longest that one Lake command or one elaboration may take.
    pub timeout: Option<Duration>,
    /// Elaborate every candidate in a fresh process instead of reusing the imported modules.
    pub isolate: bool,
}

pub struct Adapter {
    program: OsString,
    project: Option<PathBuf>,
    env: Option<Vec<(OsString, OsString)>>,
    options: Map<String, Value>,
    setup: Value,
    execution: Execution,
    worker: Mutex<Option<Worker>>,
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}

fn die_with_parent(command: &mut Command) {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::process::CommandExt;
        let parent = std::process::id() as libc::pid_t;
        unsafe {
            command.pre_exec(move || {
                if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                if libc::getppid() != parent {
                    libc::raise(libc::SIGKILL);
                }
                Ok(())
            });
        }
    }
    #[cfg(not(target_os = "linux"))]
    let _ = command;
}

/// A child in its own process group when a timeout may have to kill its descendants. Without a
/// timeout it stays in the terminal's group and receives an interrupt together with leankeel.
struct Process {
    child: Child,
    grouped: bool,
}

impl Process {
    fn spawn(command: &mut Command, timeout: Option<Duration>) -> std::io::Result<Process> {
        die_with_parent(command);
        let grouped = cfg!(unix) && timeout.is_some();
        #[cfg(unix)]
        if grouped {
            use std::os::unix::process::CommandExt;
            command.process_group(0);
        }
        let child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        Ok(Process { child, grouped })
    }

    fn kill(&mut self) {
        // A reaped child no longer owns its process ID, so signal only a running one.
        if matches!(self.child.try_wait(), Ok(None)) {
            #[cfg(unix)]
            if self.grouped {
                unsafe { libc::kill(-(self.child.id() as libc::pid_t), libc::SIGKILL) };
            }
            let _ = self.child.kill();
        }
        let _ = self.child.wait();
    }
}

impl Drop for Process {
    fn drop(&mut self) {
        self.kill();
    }
}

fn timed_out(what: &str, timeout: Duration) -> Failure {
    Failure::Timeout(format!(
        "{what} timed out after {} seconds",
        timeout.as_secs()
    ))
}

fn collect(mut stream: impl Read + Send + 'static) -> JoinHandle<Vec<u8>> {
    std::thread::spawn(move || {
        let mut bytes = Vec::new();
        let _ = stream.read_to_end(&mut bytes);
        bytes
    })
}

/// Runs a command without input to its end, or kills its process group at the timeout.
fn run_to_end(
    command: &mut Command,
    timeout: Option<Duration>,
    what: &str,
) -> Result<Output, Failure> {
    let start = Instant::now();
    let name = command.get_program().to_string_lossy().into_owned();
    let mut process = Process::spawn(command, timeout)
        .map_err(|e| Failure::Internal(format!("cannot start {name}: {e}")))?;
    drop(process.child.stdin.take());
    let stdout = collect(process.child.stdout.take().expect("stdout is piped"));
    let stderr = collect(process.child.stderr.take().expect("stderr is piped"));
    let failed = |e: std::io::Error| Failure::Internal(format!("{what} failed: {e}"));
    let status = match timeout {
        None => process.child.wait().map_err(failed)?,
        Some(timeout) => loop {
            if let Some(status) = process.child.try_wait().map_err(failed)? {
                break status;
            }
            if start.elapsed() >= timeout {
                process.kill();
                return Err(timed_out(what, timeout));
            }
            std::thread::sleep(Duration::from_millis(5));
        },
    };
    Ok(Output {
        status,
        stdout: stdout.join().unwrap_or_default(),
        stderr: stderr.join().unwrap_or_default(),
    })
}

fn output_text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// A directory that exists as long as the value.
struct TempDir(PathBuf);

impl TempDir {
    fn new(parent: &Path) -> std::io::Result<TempDir> {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        loop {
            let seq = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let path = parent.join(format!(".leankeel-{}-{seq}", std::process::id()));
            let mut builder = std::fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&path) {
                Ok(()) => return Ok(TempDir(path)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn setup_file(file: &Path, project: &Path, timeout: Option<Duration>) -> Result<Value, Failure> {
    // Concurrent Lake builds of the same dependency would write the same files.
    static BUILD: Mutex<()> = Mutex::new(());
    let _building = lock(&BUILD);
    let mut command = Command::new("lake");
    command.arg("setup-file").arg(file).current_dir(project);
    let output = run_to_end(&mut command, timeout, "lake setup-file")?;
    if !output.status.success() {
        return Err(Failure::Input(format!(
            "lake setup-file {} failed in {} ({}):\n{}",
            file.display(),
            project.display(),
            output.status,
            output_text(&output)
        )));
    }
    serde_json::from_slice(&output.stdout).map_err(|e| {
        Failure::Internal(format!(
            "invalid lake setup-file output for {} in {}: {e}",
            file.display(),
            project.display()
        ))
    })
}

fn module_setup(
    file: Option<&Path>,
    source: &str,
    project: &Path,
    timeout: Option<Duration>,
) -> Result<Value, Failure> {
    if let Some(file) = file {
        let file = std::fs::canonicalize(file)
            .map_err(|e| Failure::Input(format!("{}: {e}", file.display())))?;
        return setup_file(&file, project, timeout);
    }
    // Lake reads the imports of literal source from a file outside every library.
    let failed = |e| Failure::Internal(format!("cannot write a temporary file: {e}"));
    let dir = TempDir::new(&std::env::temp_dir()).map_err(failed)?;
    let file = dir.0.join("Input.lean");
    std::fs::write(&file, source).map_err(failed)?;
    setup_file(&file, project, timeout)
}

fn os_string_from_bytes(bytes: &[u8]) -> OsString {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        std::ffi::OsStr::from_bytes(bytes).to_owned()
    }
    #[cfg(not(unix))]
    {
        String::from_utf8_lossy(bytes).into_owned().into()
    }
}

fn lake_env(
    project: &Path,
    timeout: Option<Duration>,
) -> Result<Vec<(OsString, OsString)>, Failure> {
    const MARKER: &[u8] = b"\0__LEANKEEL_ENV__\0";
    let mut command = Command::new("lake");
    command
        .args(["env", "sh", "-c", "printf '\\0__LEANKEEL_ENV__\\0'; env -0"])
        .current_dir(project);
    let output = run_to_end(&mut command, timeout, "lake env")?;
    if !output.status.success() {
        return Err(Failure::Input(format!(
            "lake env failed in {} ({}):\n{}",
            project.display(),
            output.status,
            output_text(&output)
        )));
    }
    let start = output
        .stdout
        .windows(MARKER.len())
        .position(|window| window == MARKER)
        .map(|index| index + MARKER.len())
        .ok_or_else(|| {
            Failure::Internal(format!("invalid lake env output in {}", project.display()))
        })?;
    let mut vars = Vec::new();
    for entry in output.stdout[start..].split(|&byte| byte == 0) {
        if entry.is_empty() {
            continue;
        }
        let Some(eq) = entry.iter().position(|&byte| byte == b'=') else {
            continue;
        };
        vars.push((
            os_string_from_bytes(&entry[..eq]),
            os_string_from_bytes(&entry[eq + 1..]),
        ));
    }
    Ok(vars)
}

pub fn validate_project_dir(project: &Path) -> Result<(), Failure> {
    let metadata = std::fs::metadata(project)
        .map_err(|e| Failure::Input(format!("{}: {e}", project.display())))?;
    if !metadata.is_dir() {
        return Err(Failure::Input(format!(
            "{}: not a directory",
            project.display()
        )));
    }
    Ok(())
}

fn find_adapter() -> Result<OsString, Failure> {
    if let Some(program) = std::env::var_os("LEANKEEL_ADAPTER") {
        let path = Path::new(&program);
        if !path.is_absolute()
            && path.parent().is_some_and(|p| !p.as_os_str().is_empty())
            && let Ok(cwd) = std::env::current_dir()
        {
            return Ok(cwd.join(path).into_os_string());
        }
        return Ok(program);
    }
    let beside = std::env::current_exe()
        .ok()
        .and_then(|exe| exe.parent().map(Path::to_owned));
    let on_path = std::env::var_os("PATH").unwrap_or_default();
    beside
        .into_iter()
        .chain(std::env::split_paths(&on_path).filter(|dir| dir.is_absolute()))
        .map(|dir| dir.join(ADAPTER_NAME))
        .find(|candidate| candidate.is_file())
        .map(PathBuf::into_os_string)
        .ok_or_else(|| {
            Failure::Internal(format!(
                "LEANKEEL_ADAPTER is not set and {ADAPTER_NAME} is neither beside leankeel nor on PATH; build the adapter with `make -C native build` and set LEANKEEL_ADAPTER to `native/.lake/build/bin/{ADAPTER_NAME}`, or run leankeel via the Nix package"
            ))
        })
}

/// The toolchain that a `lean-toolchain` file names, when it names one exact version.
fn toolchain_version(text: &str) -> Option<&str> {
    let tag = text.trim().rsplit(':').next()?;
    let version = tag.strip_prefix('v').unwrap_or(tag);
    (version.starts_with(|c: char| c.is_ascii_digit()) || version.starts_with("nightly-"))
        .then_some(version)
}

fn version_matches(actual: &str, wanted: &str) -> bool {
    actual == wanted || (wanted.starts_with("nightly-") && actual.ends_with(wanted))
}

fn adapter_version(program: &OsString, timeout: Option<Duration>) -> Result<String, Failure> {
    static KNOWN: LazyLock<Mutex<HashMap<OsString, String>>> = LazyLock::new(Mutex::default);
    let mut known = lock(&KNOWN);
    if let Some(version) = known.get(program) {
        return Ok(version.clone());
    }
    let mut command = Command::new(program);
    command.arg("--lean-version");
    let output = run_to_end(&mut command, timeout, "the Lean adapter")?;
    let version = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    if !output.status.success() || !version.starts_with(|c: char| c.is_ascii_digit()) {
        return Err(Failure::Internal(format!(
            "cannot determine the Lean version of the adapter {} ({}): {}",
            Path::new(program).display(),
            output.status,
            output_text(&output).trim()
        )));
    }
    known.insert(program.clone(), version.clone());
    Ok(version)
}

/// The version of the `lean` that runs in the project, as an elan toolchain override selects it.
fn project_lean(project: &Path, timeout: Option<Duration>) -> Result<String, Failure> {
    let mut command = Command::new("lean");
    command.arg("--version").current_dir(project);
    let output = run_to_end(&mut command, timeout, "lean --version")?;
    let text = output_text(&output);
    text.split_once("version ")
        .and_then(|(_, rest)| rest.split([',', ')', ' ', '\n']).next())
        .filter(|_| output.status.success())
        .map(str::to_owned)
        .ok_or_else(|| {
            Failure::Input(format!(
                "lean --version failed in {} ({}): {}",
                project.display(),
                output.status,
                text.trim()
            ))
        })
}

fn cache_dir() -> Option<PathBuf> {
    let absolute = |name: &str| {
        std::env::var_os(name)
            .map(PathBuf::from)
            .filter(|path| path.is_absolute())
    };
    absolute("LEANKEEL_CACHE_DIR")
        .or_else(|| absolute("XDG_CACHE_HOME").map(|dir| dir.join("leankeel")))
        .or_else(|| absolute("HOME").map(|dir| dir.join(".cache/leankeel")))
}

/// The 64-bit FNV-1a hash of the parts, each followed by a 0xff byte, which UTF-8 text never
/// contains. The key of a cached build doesn't depend on the Rust version that built leankeel.
fn cache_key(parts: &[&str]) -> u64 {
    parts
        .iter()
        .flat_map(|part| part.bytes().chain([0xff]))
        .fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
            (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
        })
}

/// Builds the adapter with the project's toolchain and returns the cached executable.
fn build_adapter(
    toolchain: &str,
    version: &str,
    timeout: Option<Duration>,
) -> Result<OsString, Failure> {
    static BUILD: Mutex<()> = Mutex::new(());
    let _building = lock(&BUILD);
    let root = cache_dir().ok_or_else(|| {
        Failure::Input(
            "cannot cache an adapter: set LEANKEEL_CACHE_DIR to an absolute directory".into(),
        )
    })?;
    let key = cache_key(&[ADAPTER_SOURCE, ADAPTER_LAKEFILE]);
    let target = root.join(format!("adapter-{version}-{key:016x}"));
    let program = Path::new(".lake/build/bin").join(ADAPTER_NAME);
    if target.join(&program).is_file() {
        return Ok(target.join(program).into_os_string());
    }
    trace(|| format!("building the adapter for Lean {version}"));
    let failed = |e| {
        Failure::Input(format!(
            "cannot cache an adapter in {}: {e}",
            root.display()
        ))
    };
    std::fs::create_dir_all(&root).map_err(failed)?;
    let dir = TempDir::new(&root).map_err(failed)?;
    for (name, content) in [
        ("Main.lean", ADAPTER_SOURCE),
        ("lakefile.toml", ADAPTER_LAKEFILE),
        ("lean-toolchain", toolchain),
    ] {
        std::fs::write(dir.0.join(name), content).map_err(failed)?;
    }
    let mut command = Command::new("lake");
    command
        .arg("build")
        .current_dir(&dir.0)
        .env_remove("LEAN_SYSROOT");
    let output = run_to_end(&mut command, timeout, "building the Lean adapter")?;
    if !output.status.success() || !dir.0.join(&program).is_file() {
        return Err(Failure::Input(format!(
            "the adapter does not build with Lean {version} ({}):\n{}",
            output.status,
            output_text(&output)
        )));
    }
    match std::fs::rename(&dir.0, &target) {
        Ok(()) => {}
        // Another leankeel process finished the same build first.
        Err(_) if target.join(&program).is_file() => {}
        Err(e) => return Err(failed(e)),
    }
    Ok(target.join(program).into_os_string())
}

/// Selects an adapter that runs the Lean version named by the project's `lean-toolchain`.
fn match_toolchain(
    program: OsString,
    project: &Path,
    timeout: Option<Duration>,
) -> Result<OsString, Failure> {
    let Ok(toolchain) = std::fs::read_to_string(project.join("lean-toolchain")) else {
        return Ok(program);
    };
    let Some(wanted) = toolchain_version(&toolchain) else {
        trace(|| format!("cannot compare the toolchain {}", toolchain.trim()));
        return Ok(program);
    };
    let actual = adapter_version(&program, timeout)?;
    if version_matches(&actual, wanted) {
        return Ok(program);
    }
    let mismatch = |detail: &str| {
        Failure::Input(format!(
            "{}: the project uses Lean {wanted} and the adapter Lean {actual}; {detail}",
            project.join("lean-toolchain").display()
        ))
    };
    const ADVICE: &str = "Install the matching toolchain with elan, or set LEANKEEL_ADAPTER to an adapter built with it";
    let lean = project_lean(project, timeout)
        .map_err(|e| mismatch(&format!("{}. {ADVICE}", e.message().trim_end_matches('.'))))?;
    if !version_matches(&lean, wanted) {
        return Err(mismatch(&format!(
            "`lean` in the project is {lean}, so leankeel cannot build a matching adapter. {ADVICE}"
        )));
    }
    build_adapter(&toolchain, &lean, timeout).map_err(|e| match e {
        Failure::Timeout(_) => e,
        _ => mismatch(e.message()),
    })
}

#[derive(Deserialize)]
#[serde(rename_all = "PascalCase")]
struct Envelope {
    #[serde(rename = "ProtocolVersion")]
    _protocol_version: IgnoredAny,
    #[serde(default)]
    restart: bool,
}

enum Reply {
    Answer(String),
    Restart,
    Ended { status: ExitStatus, stdout: Vec<u8> },
}

/// A running adapter process that answers one request per line.
struct Worker {
    process: Process,
    stdin: Option<ChildStdin>,
    lines: Receiver<Vec<u8>>,
    stderr: Arc<Mutex<Vec<u8>>>,
    stderr_reader: Option<JoinHandle<()>>,
    answered: bool,
}

impl Worker {
    fn spawn(mut command: Command, timeout: Option<Duration>) -> Result<Worker, Failure> {
        const STDERR_LIMIT: usize = 64 * 1024;
        let mut process = Process::spawn(&mut command, timeout)
            .map_err(|e| Failure::Internal(format!("cannot start the Lean adapter: {e}")))?;
        let stdin = process.child.stdin.take();
        let mut stdout = BufReader::new(process.child.stdout.take().expect("stdout is piped"));
        let mut stderr_pipe = process.child.stderr.take().expect("stderr is piped");
        let (sender, lines) = channel();
        std::thread::spawn(move || {
            loop {
                let mut line = Vec::new();
                match stdout.read_until(b'\n', &mut line) {
                    Ok(1..) if sender.send(line).is_ok() => {}
                    _ => break,
                }
            }
        });
        let stderr = Arc::new(Mutex::new(Vec::new()));
        let kept = Arc::clone(&stderr);
        let stderr_reader = std::thread::spawn(move || {
            let mut buffer = [0; 4096];
            while let Ok(read @ 1..) = stderr_pipe.read(&mut buffer) {
                let mut kept = lock(&kept);
                kept.extend_from_slice(&buffer[..read]);
                let excess = kept.len().saturating_sub(STDERR_LIMIT);
                kept.drain(..excess);
            }
        });
        Ok(Worker {
            process,
            stdin,
            lines,
            stderr,
            stderr_reader: Some(stderr_reader),
            answered: false,
        })
    }

    fn request(
        &mut self,
        request: Arc<str>,
        timeout: Option<Duration>,
        last: bool,
    ) -> Result<Reply, Failure> {
        let start = Instant::now();
        let mut stdin = self.stdin.take().expect("the worker accepts requests");
        // Read while writing, since Lake or a plugin can print before reading.
        let writer = std::thread::spawn(move || {
            let written = writeln!(stdin, "{request}").and_then(|()| stdin.flush());
            (!last && written.is_ok()).then_some(stdin)
        });
        let mut output = Vec::new();
        loop {
            let line = match timeout {
                None => self
                    .lines
                    .recv()
                    .map_err(|_| RecvTimeoutError::Disconnected),
                Some(timeout) => self
                    .lines
                    .recv_timeout(timeout.saturating_sub(start.elapsed())),
            };
            match (line, timeout) {
                (Ok(line), _) => {
                    let Ok(envelope) = serde_json::from_slice::<Envelope>(&line) else {
                        output.extend(line);
                        continue;
                    };
                    self.stdin = writer.join().unwrap_or_default();
                    self.answered = true;
                    if envelope.restart {
                        return Ok(Reply::Restart);
                    }
                    let line = String::from_utf8(line)
                        .map_err(|e| Failure::Internal(format!("invalid adapter output: {e}")))?;
                    return Ok(Reply::Answer(line));
                }
                (Err(RecvTimeoutError::Timeout), Some(timeout)) => {
                    self.process.kill();
                    return Err(timed_out("elaboration", timeout));
                }
                _ => {
                    let status =
                        self.process.child.wait().map_err(|e| {
                            Failure::Internal(format!("the Lean adapter failed: {e}"))
                        })?;
                    if let Some(reader) = self.stderr_reader.take() {
                        let _ = reader.join();
                    }
                    return Ok(Reply::Ended {
                        status,
                        stdout: output,
                    });
                }
            }
        }
    }
}

impl Adapter {
    /// Prepares an adapter for one input. Lake determines the module setup from `file`, or from
    /// the imports of `source` when the input is not a file.
    pub fn new(
        file: Option<&Path>,
        source: &str,
        project: Option<PathBuf>,
        options: Map<String, Value>,
        execution: Execution,
    ) -> Result<Adapter, Failure> {
        let mut program = find_adapter()?;
        let mut env = None;
        let mut setup = Value::Null;
        if let Some(project) = &project {
            validate_project_dir(project)?;
            program = match_toolchain(program, project, execution.timeout)?;
            env = Some(lake_env(project, execution.timeout)?);
            setup = module_setup(file, source, project, execution.timeout)?;
        }
        Ok(Adapter {
            program,
            project,
            env,
            options,
            setup,
            execution,
            worker: Mutex::new(None),
        })
    }

    fn command(&self) -> Command {
        let mut command = Command::new(&self.program);
        if let Some(project) = &self.project {
            command.current_dir(project);
        }
        if let Some(env) = &self.env {
            command.env_clear().envs(env.iter().map(|(k, v)| (k, v)));
        }
        command
    }

    pub fn run(&self, file_name: &str, source: &str) -> Result<String, Failure> {
        self.run_with_hygiene(file_name, source, &[], false)
    }

    pub(crate) fn run_with_hygiene(
        &self,
        file_name: &str,
        source: &str,
        hygiene_rules: &[&str],
        collect_axioms: bool,
    ) -> Result<String, Failure> {
        let request: Arc<str> = json!({
            "ProtocolVersion": crate::PROTOCOL_VERSION,
            "FileName": file_name,
            "Source": source,
            "Options": self.options,
            "Setup": self.setup,
            "HygieneRules": hygiene_rules,
            "CollectAxioms": collect_axioms,
        })
        .to_string()
        .into();
        let timeout = self.execution.timeout;
        let isolate = self.execution.isolate;
        let mut slot = lock(&self.worker);
        loop {
            let reusable = slot.take().filter(|worker| worker.stdin.is_some());
            let mut worker = match reusable {
                Some(worker) => worker,
                None => Worker::spawn(self.command(), timeout)?,
            };
            let reused = worker.answered;
            match worker.request(Arc::clone(&request), timeout, isolate)? {
                Reply::Answer(line) => {
                    if !isolate {
                        *slot = Some(worker);
                    }
                    return Ok(line);
                }
                // Only a reused process may ask for, or silently need, a fresh one.
                Reply::Restart | Reply::Ended { .. } if reused => {
                    trace(|| "restarting the Lean adapter".into());
                }
                Reply::Restart => {
                    return Err(Failure::Internal(
                        "the Lean adapter asked to restart before any request".into(),
                    ));
                }
                Reply::Ended { status, .. } if !status.success() => {
                    return Err(Failure::Internal(format!(
                        "the Lean adapter failed ({status}): {}",
                        String::from_utf8_lossy(&lock(&worker.stderr)).trim()
                    )));
                }
                Reply::Ended { stdout, .. } => {
                    return String::from_utf8(stdout)
                        .map_err(|e| Failure::Internal(format!("invalid adapter output: {e}")));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn toolchain_names_are_compared_with_the_version_that_lean_reports() {
        assert_eq!(
            toolchain_version("leanprover/lean4:v4.35.0\n"),
            Some("4.35.0")
        );
        assert_eq!(toolchain_version("v4.36.0-rc1"), Some("4.36.0-rc1"));
        assert_eq!(toolchain_version("leanprover/lean4:stable"), None);
        let nightly = toolchain_version("leanprover/lean4:nightly-2026-12-01").unwrap();
        assert!(version_matches("4.37.0-nightly-2026-12-01", nightly));
        assert!(!version_matches("4.37.0-nightly-2026-12-02", nightly));
        assert!(!version_matches("4.35.0", "4.35.1"));
    }

    #[test]
    fn cache_keys_are_stable_and_separate_the_parts() {
        assert_eq!(cache_key(&[]), 0xcbf2_9ce4_8422_2325);
        assert_eq!(cache_key(&["foo", "bar"]), 0x3fff_2c2d_7595_e046);
        assert_ne!(cache_key(&["foo", "bar"]), cache_key(&["foob", "ar"]));
    }

    #[test]
    fn a_timeout_kills_the_descendants_of_a_command() {
        let start = Instant::now();
        let mut command = Command::new("sh");
        command.args(["-c", "sleep 30 & sleep 30"]);
        let result = run_to_end(&mut command, Some(Duration::from_millis(100)), "sleeping");
        assert!(matches!(result, Err(Failure::Timeout(_))));
        assert!(start.elapsed() < Duration::from_secs(10));
    }
}
