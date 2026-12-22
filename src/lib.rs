pub mod adapter;
pub mod plan;
pub mod policy;
pub mod verdict;

use std::path::{Path, PathBuf};

use leanfran::Nat;
use serde::{Deserialize, Serialize};

pub static DEBUG: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn trace(message: impl FnOnce() -> String) {
    use std::io::Write;
    if DEBUG.load(std::sync::atomic::Ordering::Relaxed) {
        let _ = writeln!(std::io::stderr(), "leankeel: {}", message());
    }
}

#[derive(Debug)]
pub enum Failure {
    Usage(String),
    Input(String),
    Internal(String),
}

impl Failure {
    pub fn message(&self) -> &str {
        match self {
            Failure::Usage(message) | Failure::Input(message) | Failure::Internal(message) => {
                message
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "PascalCase")]
pub struct Position {
    pub line: usize,
    pub column: usize,
    pub offset: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "PascalCase")]
pub struct Range {
    pub start: Position,
    pub end: Position,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Severity {
    Information,
    Warning,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Level {
    Allow,
    Warn,
    Deny,
}

impl Level {
    fn to_model(self) -> policy::model::Level {
        match self {
            Level::Allow => policy::model::Level::Allow,
            Level::Warn => policy::model::Level::Warn,
            Level::Deny => policy::model::Level::Deny,
        }
    }

    fn of_model(level: policy::model::Level) -> Level {
        match level {
            policy::model::Level::Allow => Level::Allow,
            policy::model::Level::Warn => Level::Warn,
            policy::model::Level::Deny => Level::Deny,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Level::Allow => "allow",
            Level::Warn => "warn",
            Level::Deny => "deny",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "PascalCase")]
pub struct Fix {
    pub title: String,
    pub range: Range,
    pub new_text: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "PascalCase")]
pub struct Diagnostic {
    pub rule: String,
    pub level: Level,
    pub severity: Severity,
    pub range: Range,
    pub message: String,
    #[serde(skip)]
    pub text: String,
    pub fixes: Vec<Fix>,
}

impl Diagnostic {
    fn key(&self) -> String {
        format!("{:?}\u{0}{}\u{0}{}", self.severity, self.rule, self.text)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FixSupport {
    Default,
    OptIn,
    None,
}

pub struct Rule {
    pub id: &'static str,
    pub option: Option<&'static str>,
    pub default: Level,
    pub fix: FixSupport,
    pub summary: &'static str,
}

pub(crate) const PROTOCOL_VERSION: u32 = 1;

pub const TRY_THIS: &str = "lean.tryThis";

const CUSTOM_AXIOM: &str = "leankeel.customAxiom";
const NON_STANDARD_AXIOM: &str = "leankeel.nonStandardAxiom";
const UNSAFE_DECL: &str = "leankeel.unsafeDecl";
const EXTERN_DECL: &str = "leankeel.externDecl";
const IMPLEMENTED_BY: &str = "leankeel.implementedBy";
const HYGIENE_RULES: &[&str] = &[
    CUSTOM_AXIOM,
    NON_STANDARD_AXIOM,
    UNSAFE_DECL,
    EXTERN_DECL,
    IMPLEMENTED_BY,
];
const STANDARD_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

pub const RULES: &[Rule] = &[
    Rule {
        id: "linter.unusedVariables",
        option: Some("linter.unusedVariables"),
        default: Level::Warn,
        fix: FixSupport::Default,
        summary: "A variable is bound and never referenced; the fix prefixes its name with `_`.",
    },
    Rule {
        id: "linter.unusedSimpArgs",
        option: Some("linter.unusedSimpArgs"),
        default: Level::Warn,
        fix: FixSupport::Default,
        summary: "A simp argument is never used; the fix removes it from the argument list.",
    },
    Rule {
        id: "linter.unnecessarySimpa",
        option: Some("linter.unnecessarySimpa"),
        default: Level::Warn,
        fix: FixSupport::Default,
        summary: "`simpa` closes a goal that `simp` already closes; the fix writes `simp`.",
    },
    Rule {
        id: "Lean.Linter.deprecatedAttr",
        option: Some("linter.deprecated"),
        default: Level::Warn,
        fix: FixSupport::Default,
        summary: "A deprecated declaration is used; the fix inserts the declared replacement.",
    },
    Rule {
        id: "hasSorry",
        option: None,
        default: Level::Warn,
        fix: FixSupport::None,
        summary: "A declaration depends on `sorry`.",
    },
    Rule {
        id: CUSTOM_AXIOM,
        option: None,
        default: Level::Allow,
        fix: FixSupport::None,
        summary: "A local declaration introduces a custom axiom.",
    },
    Rule {
        id: NON_STANDARD_AXIOM,
        option: None,
        default: Level::Allow,
        fix: FixSupport::None,
        summary: "A local declaration depends on axioms outside the allowed list.",
    },
    Rule {
        id: UNSAFE_DECL,
        option: None,
        default: Level::Allow,
        fix: FixSupport::None,
        summary: "A local declaration is unsafe.",
    },
    Rule {
        id: EXTERN_DECL,
        option: None,
        default: Level::Allow,
        fix: FixSupport::None,
        summary: "A local declaration has the extern attribute.",
    },
    Rule {
        id: IMPLEMENTED_BY,
        option: None,
        default: Level::Allow,
        fix: FixSupport::None,
        summary: "A local declaration has the implemented_by attribute.",
    },
    Rule {
        id: TRY_THIS,
        option: None,
        default: Level::Warn,
        fix: FixSupport::OptIn,
        summary: "A tactic such as `simp?` or `exact?` reports a replacement for itself.",
    },
    Rule {
        id: "lean.error",
        option: None,
        default: Level::Deny,
        fix: FixSupport::None,
        summary: "An error without a message kind. Errors are always denied.",
    },
    Rule {
        id: "lean.warning",
        option: None,
        default: Level::Warn,
        fix: FixSupport::None,
        summary: "A warning without a message kind.",
    },
    Rule {
        id: "lean.info",
        option: None,
        default: Level::Allow,
        fix: FixSupport::None,
        summary: "An informational message without a message kind.",
    },
];

pub struct Policy {
    pub settings: Vec<(String, Level)>,
    pub fix_rules: Vec<String>,
    pub allowed_axioms: Vec<String>,
}

impl Policy {
    pub fn new(settings: Vec<(String, Level)>, fix_rules: Option<Vec<String>>) -> Policy {
        let defaults = RULES.iter().map(|rule| (rule.id.to_owned(), rule.default));
        Policy {
            settings: settings.into_iter().chain(defaults).collect(),
            allowed_axioms: STANDARD_AXIOMS.iter().map(|name| (*name).into()).collect(),
            fix_rules: fix_rules.unwrap_or_else(|| {
                RULES
                    .iter()
                    .filter(|rule| rule.fix == FixSupport::Default)
                    .map(|rule| rule.id.to_owned())
                    .collect()
            }),
        }
    }

    fn level(&self, rule: &str, severity: Severity) -> Level {
        let settings = self
            .settings
            .iter()
            .map(|(name, level)| (name.clone(), level.to_model()))
            .collect();
        let severity = match severity {
            Severity::Information => policy::model::Severity::Information,
            Severity::Warning => policy::model::Severity::Warning,
            Severity::Error => policy::model::Severity::Error,
        };
        Level::of_model(policy::model::level(settings, rule, severity))
    }

    fn fixes(&self, diagnostic: &Diagnostic) -> bool {
        let selected = self.fix_rules.contains(&diagnostic.rule);
        policy::model::fixable(diagnostic.level.to_model(), selected)
    }
}

pub fn exit_code(diagnostics: &[Diagnostic]) -> i32 {
    let levels = diagnostics.iter().map(|d| d.level.to_model()).collect();
    index(policy::model::exit_code(levels)) as i32
}

fn nat(value: usize) -> Nat {
    Nat::from(value as u64)
}

fn index(value: Nat) -> usize {
    u64::try_from(value).expect("an offset fits in 64 bits") as usize
}

fn span(start: usize, stop: usize) -> plan::model::Span {
    plan::model::Span {
        start: nat(start),
        stop: nat(stop),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edit {
    pub start: usize,
    pub stop: usize,
    pub new_text: String,
}

fn uses_crlf(source: &str) -> bool {
    let total_lf = source.bytes().filter(|&b| b == b'\n').count();
    let crlf = source
        .as_bytes()
        .windows(2)
        .filter(|w| w == b"\r\n")
        .count();
    crlf > total_lf - crlf
}

fn normalize_newlines(text: &str, crlf: bool) -> String {
    if !crlf || !text.contains('\n') {
        return text.to_owned();
    }
    let mut out = String::with_capacity(text.len() + 4);
    let mut prev_cr = false;
    for ch in text.chars() {
        if ch == '\n' && !prev_cr {
            out.push('\r');
        }
        out.push(ch);
        prev_cr = ch == '\r';
    }
    out
}

pub fn apply(source: &str, edits: &[Edit]) -> Result<(String, Vec<usize>), Failure> {
    let crlf = uses_crlf(source);
    let mut order: Vec<usize> = (0..edits.len()).collect();
    order.sort_by_key(|&i| (edits[i].start, edits[i].stop));
    let spans = || {
        order
            .iter()
            .map(|&i| span(edits[i].start, edits[i].stop))
            .collect()
    };
    let mut result = String::with_capacity(source.len());
    for piece in plan::model::pieces(nat(source.len()), spans()) {
        match piece {
            plan::model::Piece::Keep { start, stop } => {
                let kept = source.get(index(start)..index(stop)).ok_or_else(|| {
                    Failure::Internal("an edit does not fall on a character boundary".into())
                })?;
                result.push_str(kept);
            }
            plan::model::Piece::Insert { index: i } => {
                let normalized = normalize_newlines(&edits[order[index(i)]].new_text, crlf);
                result.push_str(&normalized);
            }
        }
    }
    let applied = plan::model::chosen(nat(source.len()), spans())
        .into_iter()
        .map(|i| order[index(i)])
        .collect();
    Ok((result, applied))
}

#[derive(Deserialize)]
#[serde(rename_all = "PascalCase")]
struct RawFix {
    title: String,
    new_text: String,
    start: Position,
    end: Position,
}

#[derive(Deserialize)]
#[serde(rename_all = "PascalCase")]
struct RawMessage {
    kind: Option<String>,
    severity: Severity,
    start: Position,
    end: Position,
    message: String,
    text: String,
    fixes: Vec<RawFix>,
}

#[derive(Deserialize)]
#[serde(rename_all = "PascalCase")]
struct AxiomDependency {
    name: String,
    start: Position,
    end: Position,
    axioms: Vec<String>,
}

impl AxiomDependency {
    fn message(self, policy: &Policy) -> Option<RawMessage> {
        let disallowed =
            policy::model::disallowed_axioms(policy.allowed_axioms.clone(), self.axioms);
        if disallowed.is_empty() {
            return None;
        }
        let message = format!(
            "Declaration '{}' depends on disallowed axioms: {}.",
            self.name,
            disallowed.join(", ")
        );
        Some(RawMessage {
            kind: Some(NON_STANDARD_AXIOM.into()),
            severity: Severity::Warning,
            start: self.start,
            end: self.end,
            text: message.clone(),
            message,
            fixes: Vec::new(),
        })
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "PascalCase")]
struct Raw {
    protocol_version: Option<u32>,
    messages: Option<Vec<RawMessage>>,
    #[serde(default)]
    axiom_dependencies: Vec<AxiomDependency>,
    hygiene_rules: Option<Vec<String>>,
    error: Option<String>,
}

fn parse_raw(output: &str) -> Result<Raw, Failure> {
    match serde_json::from_str::<Raw>(output) {
        Ok(raw) => Ok(raw),
        Err(first_error) => output
            .lines()
            .rev()
            .find(|line| !line.trim().is_empty())
            .and_then(|line| serde_json::from_str::<Raw>(line).ok())
            .ok_or_else(|| Failure::Internal(format!("invalid adapter output: {first_error}"))),
    }
}

fn decode_messages(
    output: &str,
    policy: &Policy,
    expected_hygiene: &[&str],
) -> Result<Vec<RawMessage>, Failure> {
    let raw = parse_raw(output)?;
    match raw.protocol_version {
        Some(PROTOCOL_VERSION) => {}
        Some(other) => {
            return Err(Failure::Internal(format!(
                "adapter protocol version mismatch: expected {PROTOCOL_VERSION}, got {other}"
            )));
        }
        None => {
            return Err(Failure::Internal(
                "invalid adapter output: missing ProtocolVersion".into(),
            ));
        }
    }
    if let Some(error) = raw.error {
        return Err(Failure::Input(error));
    }
    let mut messages = raw.messages.ok_or_else(|| {
        Failure::Internal("invalid adapter output: missing Messages or Error".into())
    })?;
    let hygiene_matches = match raw.hygiene_rules {
        Some(mut actual) => {
            actual.sort();
            let mut expected: Vec<&str> = expected_hygiene.to_vec();
            expected.sort();
            actual.len() == expected.len() && actual.iter().map(String::as_str).eq(expected)
        }
        None => expected_hygiene.is_empty(),
    };
    if !hygiene_matches {
        return Err(Failure::Internal(
            "invalid adapter output: evaluated HygieneRules do not match request".into(),
        ));
    }
    messages.extend(
        raw.axiom_dependencies
            .into_iter()
            .filter_map(|entry| entry.message(policy)),
    );
    Ok(messages)
}

struct LineIndex<'a> {
    source: &'a str,
    starts: Vec<usize>,
}

impl<'a> LineIndex<'a> {
    fn new(source: &'a str) -> Self {
        let mut starts = vec![0];
        for (index, byte) in source.bytes().enumerate() {
            if byte == b'\n' {
                starts.push(index + 1);
            }
        }
        Self { source, starts }
    }

    fn line_end(&self, line: usize) -> usize {
        let start = self.starts[line];
        let before_lf = match self.starts.get(line + 1) {
            Some(&next) => next - 1,
            None => self.source.len(),
        };
        if before_lf > start && self.source.as_bytes()[before_lf - 1] == b'\r' {
            before_lf - 1
        } else {
            before_lf
        }
    }

    fn resolve_checked(&self, position: Position) -> (Position, bool) {
        if position.line == 0 {
            let offset = self.resolve_column(0, position.column).0;
            return (Position { offset, ..position }, true);
        }
        let line = position.line - 1;
        if line >= self.starts.len() {
            return (
                Position {
                    offset: self.source.len(),
                    ..position
                },
                true,
            );
        }
        let (offset, clamped) = self.resolve_column(line, position.column);
        (Position { offset, ..position }, clamped)
    }

    fn resolve_column(&self, line: usize, column: usize) -> (usize, bool) {
        let start = self.starts[line];
        let end = self.line_end(line);
        let text = &self.source[start..end];
        let mut chars = text.char_indices();
        for _ in 0..column {
            if chars.next().is_none() {
                return (end, true);
            }
        }
        let offset = chars.next().map_or(end, |(i, _)| start + i);
        (offset, false)
    }

    fn resolve(&self, position: Position) -> Position {
        // Recompute UTF-8 byte offsets from (line, column) because Lean normalizes CRLF to LF in FileMap.
        let (resolved, clamped) = self.resolve_checked(position);
        if clamped {
            trace(|| {
                format!(
                    "clamped out-of-bounds position {}:{} to offset {}",
                    position.line, position.column, resolved.offset
                )
            });
        }
        resolved
    }

    fn position_at(&self, offset: usize) -> Option<Position> {
        self.source.get(..offset)?;
        let line_idx = self.starts.partition_point(|&start| start <= offset) - 1;
        let start = self.starts[line_idx];
        let col_end = offset.min(self.line_end(line_idx));
        let prefix = self.source.get(start..col_end)?;
        Some(Position {
            line: line_idx + 1,
            column: prefix.chars().count(),
            offset,
        })
    }
}

pub struct Session {
    adapter: adapter::Adapter,
    file_name: String,
}

impl Session {
    pub fn new(
        file: Option<&Path>,
        project: Option<PathBuf>,
        options: serde_json::Map<String, serde_json::Value>,
    ) -> Result<Session, Failure> {
        let file_name = file.map_or("<input>".into(), |path| path.display().to_string());
        Ok(Session {
            adapter: adapter::Adapter::new(file, project, options)?,
            file_name,
        })
    }

    pub fn analyze(&self, source: &str, policy: &Policy) -> Result<Vec<Diagnostic>, Failure> {
        let hygiene_rules: Vec<_> = HYGIENE_RULES
            .iter()
            .copied()
            .filter(|rule| policy.level(rule, Severity::Warning) != Level::Allow)
            .collect();
        let output = self
            .adapter
            .run_with_hygiene(&self.file_name, source, &hygiene_rules)?;
        let messages = decode_messages(&output, policy, &hygiene_rules)?;
        let lines = LineIndex::new(source);
        let mut diagnostics: Vec<Diagnostic> = messages
            .into_iter()
            .map(|message| {
                let rule = match (message.kind, message.severity, message.fixes.is_empty()) {
                    (Some(kind), _, _) => kind,
                    (None, Severity::Information, false) => TRY_THIS.to_owned(),
                    (None, Severity::Information, true) => "lean.info".to_owned(),
                    (None, Severity::Warning, _) => "lean.warning".to_owned(),
                    (None, Severity::Error, _) => "lean.error".to_owned(),
                };
                Diagnostic {
                    level: policy.level(&rule, message.severity),
                    rule,
                    severity: message.severity,
                    range: Range {
                        start: lines.resolve(message.start),
                        end: lines.resolve(message.end),
                    },
                    message: message.message,
                    text: message.text,
                    fixes: message
                        .fixes
                        .into_iter()
                        .map(|fix| Fix {
                            title: fix.title,
                            range: Range {
                                start: lines.resolve(fix.start),
                                end: lines.resolve(fix.end),
                            },
                            new_text: fix.new_text,
                        })
                        .collect(),
                }
            })
            .collect();
        diagnostics.sort_by(|a, b| {
            (
                a.range.start.offset,
                a.range.end.offset,
                a.rule.as_str(),
                a.severity,
                a.message.as_str(),
            )
                .cmp(&(
                    b.range.start.offset,
                    b.range.end.offset,
                    b.rule.as_str(),
                    b.severity,
                    b.message.as_str(),
                ))
        });
        Ok(diagnostics)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "PascalCase")]
pub struct Change {
    pub rule: String,
    pub title: String,
    pub range: Range,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    #[serde(skip)]
    new_text: String,
}

impl Change {
    fn edit(&self) -> Edit {
        Edit {
            start: self.range.start.offset,
            stop: self.range.end.offset,
            new_text: self.new_text.clone(),
        }
    }
}

pub struct Fixed {
    pub source: String,
    pub applied: Vec<Change>,
    pub rejected: Vec<Change>,
    pub diagnostics: Vec<Diagnostic>,
}

fn candidates(
    diagnostics: &[Diagnostic],
    source: &str,
    policy: &Policy,
    rejected: &[Change],
) -> Vec<Change> {
    let lines = LineIndex::new(source);
    let crlf = uses_crlf(source);
    let mut found: Vec<Change> = Vec::new();
    for diagnostic in diagnostics.iter().filter(|d| policy.fixes(d)) {
        let Some(fix) = diagnostic.fixes.first() else {
            continue;
        };
        let (resolved_start, start_clamped) = lines.resolve_checked(fix.range.start);
        let (resolved_end, end_clamped) = lines.resolve_checked(fix.range.end);
        if start_clamped
            || end_clamped
            || resolved_start.offset != fix.range.start.offset
            || resolved_end.offset != fix.range.end.offset
            || fix.range.start.offset > fix.range.end.offset
        {
            trace(|| format!("skipping fix {} with out-of-bounds range", fix.title));
            continue;
        }
        let new_text = normalize_newlines(&fix.new_text, crlf);
        let Some(existing) = source.get(fix.range.start.offset..fix.range.end.offset) else {
            continue;
        };
        if existing == new_text {
            trace(|| format!("skipping no-op fix {}", fix.title));
            continue;
        }
        let change = Change {
            rule: diagnostic.rule.clone(),
            title: fix.title.clone(),
            range: fix.range,
            reason: None,
            new_text,
        };
        let same = |other: &Change| other.edit() == change.edit();
        if !rejected.iter().any(same) && !found.iter().any(same) {
            found.push(change);
        }
    }
    found
}

fn accepted(before: &[Diagnostic], after: &[Diagnostic]) -> bool {
    let keys = |diagnostics: &[Diagnostic]| diagnostics.iter().map(Diagnostic::key).collect();
    verdict::model::accept(keys(before), keys(after))
}

#[cfg(test)]
fn position_at(source: &str, offset: usize) -> Option<Position> {
    LineIndex::new(source).position_at(offset)
}

fn follow(rejected: &mut Vec<Change>, applied: &[&Change], source: &str) {
    let lines = LineIndex::new(source);
    let mut edits: Vec<Edit> = applied.iter().map(|change| change.edit()).collect();
    edits.sort_by_key(|edit| (edit.start, edit.stop));
    let edits = || {
        edits
            .iter()
            .map(|edit| (span(edit.start, edit.stop), nat(edit.new_text.len())))
            .collect()
    };
    rejected.retain_mut(|change| {
        let current = span(change.range.start.offset, change.range.end.offset);
        let Some(moved) = plan::model::shift(current, edits()) else {
            return false;
        };
        let (Some(start), Some(end)) = (
            lines.position_at(index(moved.start)),
            lines.position_at(index(moved.stop)),
        ) else {
            return false;
        };
        change.range = Range { start, end };
        true
    });
}

const REJECTION: &str =
    "the file gains a diagnostic or keeps as many as before when this fix is applied";

pub fn fix(session: &Session, source: &str, policy: &Policy) -> Result<Fixed, Failure> {
    fix_with(|text| session.analyze(text, policy), source, policy)
}

fn fix_with(
    analyze: impl Fn(&str) -> Result<Vec<Diagnostic>, Failure>,
    source: &str,
    policy: &Policy,
) -> Result<Fixed, Failure> {
    let mut current = source.to_owned();
    let mut diagnostics = analyze(&current)?;
    let mut applied: Vec<Change> = Vec::new();
    let mut rejected: Vec<Change> = Vec::new();
    loop {
        let pending = candidates(&diagnostics, &current, policy, &rejected);
        if pending.is_empty() {
            break;
        }
        let edits: Vec<Edit> = pending.iter().map(Change::edit).collect();
        let (next, chosen) = apply(&current, &edits)?;
        if chosen.is_empty() {
            break;
        }
        let chosen: Vec<&Change> = chosen.into_iter().map(|i| &pending[i]).collect();
        let verify = |next: &str| -> Result<Option<Vec<Diagnostic>>, Failure> {
            if next == current {
                return Ok(None);
            }
            let after = analyze(next)?;
            Ok(accepted(&diagnostics, &after).then_some(after))
        };
        if let Some(after) = verify(&next)? {
            trace(|| format!("accepted {} fixes together", chosen.len()));
            follow(&mut rejected, &chosen, &next);
            applied.extend(chosen.into_iter().cloned());
            current = next;
            diagnostics = after;
            continue;
        }
        let retry_individually = chosen.len() > 1;
        if retry_individually {
            trace(|| format!("{} fixes fail together; trying each", chosen.len()));
        }
        for change in chosen {
            if retry_individually {
                let (next, _) = apply(&current, &[change.edit()])?;
                if let Some(after) = verify(&next)? {
                    trace(|| format!("accepted {}", change.title));
                    follow(&mut rejected, &[change], &next);
                    applied.push(change.clone());
                    current = next;
                    diagnostics = after;
                    break;
                }
            }
            trace(|| format!("rejected {}", change.title));
            rejected.push(Change {
                reason: Some(REJECTION.into()),
                ..change.clone()
            });
        }
    }
    Ok(Fixed {
        source: current,
        applied,
        rejected,
        diagnostics,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn edit(start: usize, stop: usize, new_text: &str) -> Edit {
        Edit {
            start,
            stop,
            new_text: new_text.into(),
        }
    }

    fn change(start: usize, stop: usize, new_text: &str) -> Change {
        let at = |offset| Position {
            line: 1,
            column: offset,
            offset,
        };
        Change {
            rule: "rule".into(),
            title: "title".into(),
            range: Range {
                start: at(start),
                end: at(stop),
            },
            reason: None,
            new_text: new_text.into(),
        }
    }

    #[test]
    fn missing_adapter_payload_is_not_a_clean_result() {
        let policy = Policy::new(Vec::new(), None);
        assert!(matches!(
            decode_messages("{}", &policy, &[]),
            Err(Failure::Internal(_))
        ));
        assert!(matches!(
            decode_messages(r#"{"Messages":[]}"#, &policy, &[]),
            Err(Failure::Internal(_))
        ));
        assert!(matches!(
            decode_messages(r#"{"ProtocolVersion":2,"Messages":[]}"#, &policy, &[]),
            Err(Failure::Internal(_))
        ));
        assert!(matches!(
            decode_messages(r#"{"ProtocolVersion":1}"#, &policy, &[]),
            Err(Failure::Internal(_))
        ));
        assert!(
            decode_messages(r#"{"ProtocolVersion":1,"Messages":[]}"#, &policy, &[])
                .unwrap()
                .is_empty()
        );
        assert!(
            decode_messages(
                "plugin noise\n{\"ProtocolVersion\":1,\"Messages\":[]}\n",
                &policy,
                &[],
            )
            .unwrap()
            .is_empty()
        );
        assert!(matches!(
            decode_messages(
                r#"{"ProtocolVersion":1,"Error":"unknown option"}"#,
                &policy,
                &[],
            ),
            Err(Failure::Input(error)) if error == "unknown option"
        ));
        assert!(matches!(
            decode_messages(
                r#"{"ProtocolVersion":1,"Messages":[]}"#,
                &policy,
                &[CUSTOM_AXIOM],
            ),
            Err(Failure::Internal(_))
        ));
        assert!(matches!(
            decode_messages(
                r#"{"ProtocolVersion":1,"Messages":[],"HygieneRules":["leankeel.unsafeDecl"]}"#,
                &policy,
                &[CUSTOM_AXIOM],
            ),
            Err(Failure::Internal(_))
        ));
        assert!(
            decode_messages(
                r#"{"ProtocolVersion":1,"Messages":[],"HygieneRules":["leankeel.customAxiom"]}"#,
                &policy,
                &[CUSTOM_AXIOM],
            )
            .unwrap()
            .is_empty()
        );
    }

    #[test]
    fn applies_disjoint_edits_in_source_order() {
        let edits = [edit(6, 11, "keel"), edit(0, 5, "lean")];
        let (text, applied) = apply("hello world", &edits).unwrap();
        assert_eq!(text, "lean keel");
        assert_eq!(applied, [1, 0]);
    }

    #[test]
    fn skips_an_edit_that_overlaps_an_earlier_one() {
        let edits = [edit(0, 5, "a"), edit(3, 8, "b"), edit(8, 11, "c")];
        let (text, applied) = apply("hello world", &edits).unwrap();
        assert_eq!(text, "a woc");
        assert_eq!(applied, [0, 2]);
    }

    #[test]
    fn skips_an_edit_outside_the_text() {
        let (text, applied) = apply("abc", &[edit(2, 9, "x"), edit(2, 1, "y")]).unwrap();
        assert_eq!(text, "abc");
        assert!(applied.is_empty());
    }

    #[test]
    fn no_edits_keep_the_text() {
        assert_eq!(apply("abc", &[]).unwrap().0, "abc");
    }

    #[test]
    fn inserts_at_a_point() {
        let (text, applied) = apply("ab", &[edit(1, 1, "-")]).unwrap();
        assert_eq!(text, "a-b");
        assert_eq!(applied, [0]);
    }

    #[test]
    fn reports_an_edit_inside_a_character() {
        assert!(matches!(
            apply("é", &[edit(1, 1, "x")]),
            Err(Failure::Internal(_))
        ));
    }

    #[test]
    fn rejected_fixes_follow_the_applied_edits() {
        let source = "ab\ncdefgh";
        let (next, _) = apply(source, &[edit(0, 1, "xyz"), edit(4, 5, "")]).unwrap();
        assert_eq!(next, "xyzb\ncefgh");
        let mut rejected = vec![change(1, 2, "B"), change(3, 4, "C"), change(6, 8, "G")];
        let applied = [change(0, 1, "xyz"), change(4, 5, "")];
        follow(&mut rejected, &applied.iter().collect::<Vec<_>>(), &next);
        let spans: Vec<_> = rejected
            .iter()
            .map(|c| (c.range.start.offset, c.range.end.offset))
            .collect();
        assert_eq!(spans, [(3, 4), (5, 6), (7, 9)]);
        assert_eq!(rejected[2].range.start.line, 2);
        assert_eq!(rejected[2].range.start.column, 2);
        assert_eq!(&next[7..9], "fg");
    }

    #[test]
    fn a_rejected_fix_touched_by_an_applied_edit_is_forgotten() {
        let mut rejected = vec![change(2, 6, "x"), change(8, 9, "y")];
        let applied = [change(4, 5, "")];
        follow(
            &mut rejected,
            &applied.iter().collect::<Vec<_>>(),
            "0123567890",
        );
        assert_eq!(rejected.len(), 1);
        assert_eq!(rejected[0].range.start.offset, 7);
    }

    #[test]
    fn a_fix_is_kept_only_when_diagnostics_shrink_without_new_ones() {
        let keys = |names: &[&str]| names.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        assert!(verdict::model::accept(keys(&["a", "b"]), keys(&["b"])));
        assert!(!verdict::model::accept(keys(&["a", "b"]), keys(&["c"])));
        assert!(!verdict::model::accept(keys(&["a"]), keys(&["a"])));
        assert!(!verdict::model::accept(
            keys(&["a", "b"]),
            keys(&["b", "b"])
        ));
    }

    #[test]
    fn errors_are_denied_whatever_the_settings_say() {
        let policy = Policy::new(vec![("lean.error".into(), Level::Allow)], None);
        assert_eq!(policy.level("lean.error", Severity::Error), Level::Deny);
    }

    #[test]
    fn settings_precede_the_defaults() {
        let policy = Policy::new(vec![("hasSorry".into(), Level::Deny)], None);
        assert_eq!(policy.level("hasSorry", Severity::Warning), Level::Deny);
        assert_eq!(policy.level(TRY_THIS, Severity::Information), Level::Warn);
        assert_eq!(
            policy.level("lean.info", Severity::Information),
            Level::Allow
        );
        assert_eq!(policy.level("some.linter", Severity::Warning), Level::Warn);
    }

    #[test]
    fn an_overlapping_fix_is_tried_after_the_first_is_rejected() {
        let range = |start, stop| Range {
            start: Position {
                line: 1,
                column: start,
                offset: start,
            },
            end: Position {
                line: 1,
                column: stop,
                offset: stop,
            },
        };
        let warning = |text: &str, title: &str, start, stop, new_text: &str| Diagnostic {
            rule: "linter.unusedSimpArgs".into(),
            level: Level::Warn,
            severity: Severity::Warning,
            range: range(start, stop),
            message: text.into(),
            text: text.into(),
            fixes: vec![Fix {
                title: title.into(),
                range: range(start, stop),
                new_text: new_text.into(),
            }],
        };
        let error = || Diagnostic {
            rule: "lean.error".into(),
            level: Level::Deny,
            severity: Severity::Error,
            range: range(0, 0),
            message: "broken".into(),
            text: "broken".into(),
            fixes: Vec::new(),
        };
        let first = warning("first warning", "first", 0, 4, "bad");
        let second = warning("second warning", "second", 2, 5, "ok");
        let policy = Policy::new(Vec::new(), None);
        let attempts = std::cell::RefCell::new(Vec::new());
        let fixed = fix_with(
            |text| {
                attempts.borrow_mut().push(text.to_owned());
                Ok(match text {
                    "aa bb" => vec![first.clone(), second.clone()],
                    "aaok" => vec![first.clone()],
                    _ => vec![error()],
                })
            },
            "aa bb",
            &policy,
        )
        .unwrap();
        assert_eq!(attempts.into_inner(), ["aa bb", "badb", "aaok", "bad"]);
        assert_eq!(fixed.source, "aaok");
        assert_eq!(fixed.applied.len(), 1);
        assert_eq!(fixed.applied[0].title, "second");
        assert_eq!(fixed.rejected.len(), 1);
        assert_eq!(fixed.rejected[0].title, "first");
    }

    #[test]
    fn position_at_and_line_index_handle_boundaries_and_crlf_safely() {
        let source = "αβ\r\ncd\r";
        assert_eq!(
            position_at(source, 0),
            Some(Position {
                line: 1,
                column: 0,
                offset: 0
            })
        );
        // Mid-codepoint inside 'α' (2-byte UTF-8) returns None instead of panicking.
        assert_eq!(position_at(source, 1), None);
        assert_eq!(
            position_at(source, 2),
            Some(Position {
                line: 1,
                column: 1,
                offset: 2
            })
        );
        // At '\r' before '\n', column clamps to logical line end (column 2).
        assert_eq!(
            position_at(source, 4),
            Some(Position {
                line: 1,
                column: 2,
                offset: 4
            })
        );
        assert_eq!(
            position_at(source, 5),
            Some(Position {
                line: 1,
                column: 2,
                offset: 5
            })
        );
        // Second line ending in lone '\r' treats '\r' consistently with CRLF lines.
        assert_eq!(
            position_at(source, 6),
            Some(Position {
                line: 2,
                column: 0,
                offset: 6
            })
        );
        assert_eq!(
            position_at(source, 8),
            Some(Position {
                line: 2,
                column: 2,
                offset: 8
            })
        );
        assert_eq!(
            position_at(source, 9),
            Some(Position {
                line: 2,
                column: 2,
                offset: 9
            })
        );
        // Out-of-bounds offset returns None instead of panicking.
        assert_eq!(position_at(source, 10), None);
        assert_eq!(position_at(source, usize::MAX), None);

        let lines = LineIndex::new(source);
        let (end_line2, clamped_end2) = lines.resolve_checked(Position {
            line: 2,
            column: 2,
            offset: 0,
        });
        assert!(!clamped_end2);
        assert_eq!(end_line2.offset, 8);
        let (over_col, clamped_col) = lines.resolve_checked(Position {
            line: 2,
            column: 3,
            offset: 0,
        });
        assert!(clamped_col);
        assert_eq!(over_col.offset, 8);
        let (_, clamped_line0) = lines.resolve_checked(Position {
            line: 0,
            column: 0,
            offset: 0,
        });
        assert!(clamped_line0);

        // follow drops a rejected change if its shifted span were non-boundary rather than panicking.
        let mut rejected = vec![Change {
            rule: "r".into(),
            title: "t".into(),
            range: Range {
                start: Position {
                    line: 1,
                    column: 1,
                    offset: 1,
                },
                end: Position {
                    line: 1,
                    column: 2,
                    offset: 2,
                },
            },
            reason: None,
            new_text: "z".into(),
        }];
        follow(&mut rejected, &[], "αβ");
        assert!(rejected.is_empty());
    }

    #[test]
    fn clamped_fix_ranges_are_excluded_and_crlf_multiline_inserts_are_normalized() {
        let crlf_source = "a\r\nb\r\n";
        let (out, _) = apply(crlf_source, &[edit(0, 1, "x\ny")]).unwrap();
        assert_eq!(out, "x\r\ny\r\nb\r\n");

        let policy = Policy::new(Vec::new(), None);
        let clamped_diag = Diagnostic {
            rule: "linter.unusedSimpArgs".into(),
            level: Level::Warn,
            severity: Severity::Warning,
            range: Range {
                start: Position {
                    line: 1,
                    column: 0,
                    offset: 0,
                },
                end: Position {
                    line: 1,
                    column: 99,
                    offset: 4,
                },
            },
            message: "bad range".into(),
            text: "bad range".into(),
            fixes: vec![Fix {
                title: "clamped".into(),
                range: Range {
                    start: Position {
                        line: 1,
                        column: 0,
                        offset: 0,
                    },
                    end: Position {
                        line: 1,
                        column: 99,
                        offset: 4,
                    },
                },
                new_text: "z".into(),
            }],
        };
        assert!(candidates(&[clamped_diag], "abcd", &policy, &[]).is_empty());
    }

    #[test]
    fn noop_fix_is_neither_applied_nor_double_counted_with_real_fixes() {
        let range = |start, stop| Range {
            start: Position {
                line: 1,
                column: start,
                offset: start,
            },
            end: Position {
                line: 1,
                column: stop,
                offset: stop,
            },
        };
        let warning = |text: &str, title: &str, start, stop, new_text: &str| Diagnostic {
            rule: "linter.unusedSimpArgs".into(),
            level: Level::Warn,
            severity: Severity::Warning,
            range: range(start, stop),
            message: text.into(),
            text: text.into(),
            fixes: vec![Fix {
                title: title.into(),
                range: range(start, stop),
                new_text: new_text.into(),
            }],
        };
        let noop = warning("noop warning", "noop", 0, 2, "aa");
        let real = warning("real warning", "real", 3, 5, "cc");
        let policy = Policy::new(Vec::new(), None);
        let fixed = fix_with(
            |text| {
                Ok(match text {
                    "aa bb" => vec![noop.clone(), real.clone()],
                    "aa cc" => vec![noop.clone()],
                    other => panic!("unexpected candidate text: {other}"),
                })
            },
            "aa bb",
            &policy,
        )
        .unwrap();
        assert_eq!(fixed.source, "aa cc");
        assert_eq!(fixed.applied.len(), 1);
        assert_eq!(fixed.applied[0].title, "real");
        assert!(fixed.rejected.is_empty());
    }

    #[test]
    fn large_edit_batch_runs_on_two_mib_stack_and_shifts_across_many_edits() {
        const COUNT: usize = 20_000;
        let handle = std::thread::Builder::new()
            .name("large-edit-batch".into())
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let source = "xy ".repeat(COUNT);
                let edits: Vec<Edit> = (0..COUNT).map(|i| edit(i * 3, i * 3 + 2, "abc")).collect();
                let (result, applied) = apply(&source, &edits).unwrap();
                assert_eq!(applied.len(), COUNT);
                assert_eq!(result.len(), COUNT * 4);
                assert!(result.starts_with("abc abc "));
                assert!(result.ends_with("abc "));

                // Verify multi-edit shift accumulation and width preservation across >2 edits.
                let mut rejected = vec![change(COUNT * 3 - 3, COUNT * 3 - 1, "tail")];
                let applied_changes: Vec<Change> =
                    (0..100).map(|i| change(i * 3, i * 3 + 2, "abcd")).collect();
                let refs: Vec<&Change> = applied_changes.iter().collect();
                let shifted_source =
                    format!("{}{}", "abcd ".repeat(100), "xy ".repeat(COUNT - 100));
                follow(&mut rejected, &refs, &shifted_source);
                assert_eq!(rejected.len(), 1);
                let expected_start = COUNT * 3 - 3 + 200;
                assert_eq!(rejected[0].range.start.offset, expected_start);
                assert_eq!(rejected[0].range.end.offset, expected_start + 2);
            })
            .unwrap();
        handle.join().unwrap();
    }
}
