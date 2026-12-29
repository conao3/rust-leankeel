use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::Value;

struct Run {
    code: i32,
    stdout: String,
    stderr: String,
}

impl Run {
    fn json(&self) -> Value {
        serde_json::from_str(&self.stdout)
            .unwrap_or_else(|e| panic!("{e}: {}\n{}", self.stdout, self.stderr))
    }
}

/// Runs the leankeel binary with HOME redirected to a temporary directory so tests do not
/// touch the user's cache. When Lean is managed by elan, keep its toolchain directory visible
/// through ELAN_HOME because elan otherwise resolves it relative to the overridden HOME.
fn leankeel_command() -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_leankeel"));
    command.env("HOME", std::env::temp_dir());
    if std::env::var_os("ELAN_HOME").is_none()
        && let Some(home) = std::env::var_os("HOME")
    {
        let elan_home = PathBuf::from(home).join(".elan");
        if elan_home.is_dir() {
            command.env("ELAN_HOME", elan_home);
        }
    }
    command
}

fn leankeel_in(dir: &Path, args: &[&str], stdin: &str) -> Run {
    let mut child = leankeel_command()
        .args(args)
        .current_dir(dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(stdin.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    Run {
        code: output.status.code().unwrap(),
        stdout: String::from_utf8(output.stdout).unwrap(),
        stderr: String::from_utf8(output.stderr).unwrap(),
    }
}

fn leankeel(args: &[&str]) -> Run {
    leankeel_in(Path::new("."), args, "")
}

fn check(source: &str) -> Value {
    leankeel(&["source", "check-source", "--source", source]).json()
}

fn fix(source: &str, extra: &[&str]) -> Value {
    let mut args = vec!["source", "fix-source", "--source", source];
    args.extend(extra);
    leankeel(&args).json()
}

fn rules(report: &Value) -> Vec<&str> {
    report["Diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .map(|d| d["Rule"].as_str().unwrap())
        .collect()
}

fn workspace(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("leankeel-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn copy_tree(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_tree(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), target).unwrap();
        }
    }
}

const UNUSED_VARIABLE: &str = "def first (x y : Nat) : Nat :=\n  let z := 3\n  x + 1\n";
const UNUSED_SIMP_ARG: &str = "example (xs : List Nat) : xs ++ [] = xs := by\n  simp [List.append_nil, Nat.add_comm, Nat.mul_comm]\n";
const DEPRECATED: &str = "@[deprecated Nat.add_comm (since := \"2026-01-01\")]\ntheorem oldAddComm (a b : Nat) : a + b = b + a := Nat.add_comm a b\n\nexample (a b : Nat) : a + b = b + a := oldAddComm a b\n";
const SHADOWING_FIX: &str = "def pick (_y : Nat) (y : String) : Nat := _y\n";
const SIMP_QUESTION: &str = "example (xs : List Nat) : xs ++ [] = xs := by\n  simp?\n";

#[test]
fn clean_source_has_no_diagnostics() {
    let run = leankeel(&[
        "source",
        "check-source",
        "--source",
        "def double (n : Nat) : Nat := n + n\n",
    ]);
    assert_eq!(run.code, 0, "{}", run.stderr);
    let report = run.json();
    assert_eq!(report["Diagnostics"], serde_json::json!([]));
    assert_eq!(report["Summary"]["Warn"], 0);
}

#[test]
fn unused_variable_is_reported_with_its_fix() {
    let report = check(UNUSED_VARIABLE);
    assert_eq!(
        rules(&report),
        ["linter.unusedVariables", "linter.unusedVariables"]
    );
    let first = &report["Diagnostics"][0];
    assert_eq!(first["Level"], "warn");
    assert_eq!(first["Severity"], "warning");
    assert_eq!(first["Range"]["Start"]["Line"], 1);
    assert_eq!(first["Range"]["Start"]["Column"], 13);
    assert_eq!(first["Range"]["Start"]["Offset"], 13);
    assert_eq!(first["Fixes"][0]["NewText"], "_y");
    assert_eq!(first["Fixes"][0]["Range"]["End"]["Offset"], 14);
    assert_eq!(report["Summary"]["Fixable"], 2);
}

#[test]
fn unused_variable_is_fixed_and_the_result_is_clean() {
    let fixed = fix(UNUSED_VARIABLE, &[]);
    assert_eq!(fixed["Changed"], true);
    let source = fixed["Source"].as_str().unwrap();
    assert_eq!(
        source,
        "def first (x _y : Nat) : Nat :=\n  let _z := 3\n  x + 1\n"
    );
    assert_eq!(fixed["Applied"].as_array().unwrap().len(), 2);
    assert_eq!(fixed["Diagnostics"], serde_json::json!([]));
    assert_eq!(rules(&check(source)), Vec::<&str>::new());
    let again = fix(source, &[]);
    assert_eq!(again["Changed"], false);
    assert_eq!(again["Source"], source);
}

#[test]
fn overlapping_simp_fixes_are_applied_over_several_rounds() {
    let report = check(UNUSED_SIMP_ARG);
    assert_eq!(
        rules(&report),
        ["linter.unusedSimpArgs", "linter.unusedSimpArgs"]
    );
    let fixed = fix(UNUSED_SIMP_ARG, &[]);
    assert_eq!(
        fixed["Source"],
        "example (xs : List Nat) : xs ++ [] = xs := by\n  simp [List.append_nil]\n"
    );
    assert_eq!(fixed["Applied"].as_array().unwrap().len(), 2);
    assert_eq!(fixed["Diagnostics"], serde_json::json!([]));
}

#[test]
fn deprecated_name_is_replaced() {
    assert_eq!(rules(&check(DEPRECATED)), ["Lean.Linter.deprecatedAttr"]);
    let fixed = fix(DEPRECATED, &[]);
    assert!(
        fixed["Source"]
            .as_str()
            .unwrap()
            .ends_with("b + a := Nat.add_comm a b\n")
    );
    assert_eq!(fixed["Applied"][0]["Rule"], "Lean.Linter.deprecatedAttr");
    assert_eq!(fixed["Diagnostics"], serde_json::json!([]));
}

#[test]
fn a_fix_that_breaks_the_file_is_rejected() {
    let fixed = fix(SHADOWING_FIX, &[]);
    assert_eq!(fixed["Changed"], false);
    assert_eq!(fixed["Source"], SHADOWING_FIX);
    assert_eq!(fixed["Applied"], serde_json::json!([]));
    assert_eq!(fixed["Rejected"][0]["Rule"], "linter.unusedVariables");
    assert_eq!(fixed["Rejected"][0]["Title"], "Try this: _y");
    assert!(fixed["Rejected"][0]["Reason"].is_string());
    assert_eq!(rules(&fixed), ["linter.unusedVariables"]);
    assert_eq!(fixed["Summary"]["Rejected"], 1);
}

#[test]
fn a_breaking_fix_does_not_block_the_other_fixes() {
    let source = format!("{SHADOWING_FIX}\n{UNUSED_VARIABLE}");
    let fixed = fix(&source, &[]);
    let expected =
        format!("{SHADOWING_FIX}\ndef first (x _y : Nat) : Nat :=\n  let _z := 3\n  x + 1\n");
    assert_eq!(fixed["Source"], expected.as_str());
    assert_eq!(fixed["Applied"].as_array().unwrap().len(), 2);
    assert_eq!(fixed["Rejected"].as_array().unwrap().len(), 1);
    assert_eq!(rules(&fixed), ["linter.unusedVariables"]);
}

#[test]
fn try_this_is_reported_and_fixed_only_on_request() {
    let report = check(SIMP_QUESTION);
    assert_eq!(rules(&report), ["lean.tryThis"]);
    assert_eq!(
        report["Diagnostics"][0]["Fixes"][0]["NewText"],
        "simp only [List.append_nil]"
    );
    assert_eq!(fix(SIMP_QUESTION, &[])["Changed"], false);
    let fixed = fix(SIMP_QUESTION, &["--rules", "lean.tryThis"]);
    assert_eq!(
        fixed["Source"],
        "example (xs : List Nat) : xs ++ [] = xs := by\n  simp only [List.append_nil]\n"
    );
    assert_eq!(fixed["Diagnostics"], serde_json::json!([]));
}

#[test]
fn rules_limit_the_applied_fixes() {
    let source = format!("{DEPRECATED}\n{UNUSED_VARIABLE}");
    let fixed = fix(&source, &["--rules", "Lean.Linter.deprecatedAttr"]);
    assert_eq!(fixed["Applied"].as_array().unwrap().len(), 1);
    assert_eq!(
        rules(&fixed),
        ["linter.unusedVariables", "linter.unusedVariables"]
    );
}

#[test]
fn offsets_follow_multibyte_text() {
    let source = "-- 日本語のコメント\ndef «加算» (α β : Nat) : Nat :=\n  α + 1\n";
    let report = check(source);
    let start = &report["Diagnostics"][0]["Range"]["Start"];
    assert_eq!(start["Line"], 2);
    assert_eq!(start["Column"], 12);
    assert_eq!(start["Offset"], source.find('β').unwrap());
    let fixed = fix(source, &[]);
    assert_eq!(
        fixed["Source"],
        "-- 日本語のコメント\ndef «加算» (α _β : Nat) : Nat :=\n  α + 1\n"
    );
}

#[test]
fn sorry_is_reported_without_a_fix() {
    let source = "theorem pending : 1 + 1 = 2 := by\n  sorry\n";
    let report = check(source);
    assert_eq!(rules(&report), ["hasSorry"]);
    assert_eq!(report["Diagnostics"][0]["Fixes"], serde_json::json!([]));
    assert_eq!(fix(source, &[])["Changed"], false);
}

const PROOF_HYGIENE_RULES: &[&str] = &[
    "leankeel.customAxiom",
    "leankeel.nonStandardAxiom",
    "leankeel.unsafeDecl",
    "leankeel.externDecl",
    "leankeel.implementedBy",
];

const PROOF_HYGIENE_SOURCE: &str = r#"
-- 日本語
private axiom α : True
theorem assumesAlpha : True := α
theorem computed : 1 + 1 = 2 := by native_decide
unsafe def risky (n : Nat) : Nat := if n == 0 then n else risky (n - 1)
@[extern "lean_nat_add"] opaque foreignAdd (a b : Nat) : Nat := a + b
def replacement : Nat := 1
@[implemented_by replacement] def exposed : Nat := 0
"#;

fn hygiene_settings(level: &str) -> String {
    let mut config = String::from("[rules]\n");
    for rule in PROOF_HYGIENE_RULES {
        config.push_str(&format!("{rule:?} = {level:?}\n"));
    }
    config
}

#[test]
fn proof_hygiene_is_silent_by_default() {
    let run = leankeel(&["source", "check-source", "--source", PROOF_HYGIENE_SOURCE]);
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(run.json()["Diagnostics"], serde_json::json!([]));
}

#[test]
fn proof_hygiene_reports_local_declarations_at_their_names() {
    let dir = workspace("proof-hygiene");
    let expected = [
        ("leankeel.customAxiom", "α", "custom axiom"),
        ("leankeel.nonStandardAxiom", "assumesAlpha", "α"),
        ("leankeel.nonStandardAxiom", "computed", "native_decide"),
        ("leankeel.unsafeDecl", "risky", "unsafe"),
        ("leankeel.externDecl", "foreignAdd", "extern"),
        ("leankeel.implementedBy", "exposed", "replacement"),
    ];
    for (level, code) in [("warn", 0), ("deny", 254)] {
        std::fs::write(dir.join("leankeel.toml"), hygiene_settings(level)).unwrap();
        let run = leankeel_in(
            &dir,
            &["source", "check-source", "--source", PROOF_HYGIENE_SOURCE],
            "",
        );
        assert_eq!(run.code, code, "{}\n{}", run.stdout, run.stderr);
        let report = run.json();
        let diagnostics = report["Diagnostics"].as_array().unwrap();
        assert_eq!(diagnostics.len(), expected.len(), "{report}");
        for (diagnostic, (rule, name, message)) in diagnostics.iter().zip(expected) {
            assert_eq!(diagnostic["Rule"], rule);
            assert_eq!(diagnostic["Level"], level);
            assert_eq!(diagnostic["Severity"], "warning");
            assert_eq!(diagnostic["Fixes"], serde_json::json!([]));
            assert!(
                diagnostic["Message"].as_str().unwrap().contains(message),
                "{diagnostic}"
            );
            let range = &diagnostic["Range"];
            let start = range["Start"]["Offset"].as_u64().unwrap() as usize;
            let end = range["End"]["Offset"].as_u64().unwrap() as usize;
            assert_eq!(&PROOF_HYGIENE_SOURCE[start..end], name);
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn proof_hygiene_checks_private_module_declarations_and_transitive_sorry() {
    let dir = workspace("proof-hygiene-sorry");
    std::fs::write(
        dir.join("leankeel.toml"),
        "[rules]\nhasSorry = \"allow\"\n\"leankeel.nonStandardAxiom\" = \"deny\"\n",
    )
    .unwrap();
    let source = "module\n\ntheorem pending : True := by sorry\ndef downstream : Subtype (fun _ : Nat => True) := ⟨0, pending⟩\n";
    let run = leankeel_in(&dir, &["source", "check-source", "--source", source], "");
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    assert_eq!(rules(&report), ["leankeel.nonStandardAxiom"; 2]);
    for (diagnostic, name) in report["Diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .zip(["pending", "downstream"])
    {
        let message = diagnostic["Message"].as_str().unwrap();
        assert!(
            message.contains(name) && message.contains("sorryAx"),
            "{message}"
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn proof_hygiene_checks_imported_axiom_dependencies_on_local_declarations() {
    let dir = workspace("proof-hygiene-import");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/extension"),
        &dir,
    );
    std::fs::write(dir.join("leankeel.toml"), hygiene_settings("deny")).unwrap();
    std::fs::write(dir.join("Ext/Assumptions.lean"), "axiom imported : True\n").unwrap();
    std::fs::write(
        dir.join("Ext/Use.lean"),
        "import Ext.Assumptions\ntheorem localProof : True := imported\n",
    )
    .unwrap();
    let run = leankeel_in(
        &dir,
        &["source", "check-source", "--file", "Ext/Use.lean"],
        "",
    );
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    assert_eq!(rules(&report), ["leankeel.nonStandardAxiom"]);
    assert_eq!(
        report["Diagnostics"][0]["Message"],
        "Declaration 'localProof' depends on disallowed axioms: imported."
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn proof_hygiene_accepts_the_standard_axioms() {
    let dir = workspace("proof-hygiene-standard");
    let config = hygiene_settings("deny");
    std::fs::write(dir.join("leankeel.toml"), &config).unwrap();
    let source = r#"
theorem logical {p q : Prop} (h : p ↔ q) : p = q := propext h
noncomputable def chosen : Nat := Classical.choice ⟨7⟩
theorem quotient :
    Quot.mk (fun _ _ : Nat => True) 0 = Quot.mk (fun _ _ : Nat => True) 1 :=
  Quot.sound trivial
"#;
    let run = leankeel_in(&dir, &["source", "check-source", "--source", source], "");
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(run.json()["Diagnostics"], serde_json::json!([]));

    std::fs::write(
        dir.join("leankeel.toml"),
        format!("{config}\n[axioms]\nallow = []\n"),
    )
    .unwrap();
    let run = leankeel_in(&dir, &["source", "check-source", "--source", source], "");
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    assert_eq!(rules(&report), ["leankeel.nonStandardAxiom"; 3]);
    for (diagnostic, axiom) in report["Diagnostics"].as_array().unwrap().iter().zip([
        "propext",
        "Classical.choice",
        "Quot.sound",
    ]) {
        assert!(
            diagnostic["Message"].as_str().unwrap().contains(axiom),
            "{diagnostic}"
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn proof_hygiene_skips_only_the_generated_constructor_index() {
    let dir = workspace("proof-hygiene-ctor-idx");
    std::fs::write(dir.join("leankeel.toml"), hygiene_settings("deny")).unwrap();
    let source = r#"
inductive Choice where
  | left (n : Nat)
  | right
private inductive Hidden where
  | left
  | right
"#;
    let run = leankeel_in(&dir, &["source", "check-source", "--source", source], "");
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(run.json()["Diagnostics"], serde_json::json!([]));

    let source = r#"
set_option genCtorIdx false in
inductive Choice where
  | left (n : Nat)
  | right
def Choice.ctorIdx._impl : Choice → Nat := fun _ => 7
@[implemented_by Choice.ctorIdx._impl] def Choice.ctorIdx : Choice → Nat
  | .left _ => 0
  | .right => 1
"#;
    let run = leankeel_in(&dir, &["source", "check-source", "--source", source], "");
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    assert_eq!(rules(&report), ["leankeel.implementedBy"]);
    assert!(
        report["Diagnostics"][0]["Message"]
            .as_str()
            .unwrap()
            .contains("Choice.ctorIdx"),
        "{report}"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn an_axiom_allow_list_permits_only_named_axioms() {
    let dir = workspace("proof-hygiene-config");
    let config = "[rules]\n\"leankeel.nonStandardAxiom\" = \"deny\"\n[axioms]\n";
    std::fs::write(
        dir.join("leankeel.toml"),
        format!("{config}allow = [\"Assumptions.accepted\"]\n"),
    )
    .unwrap();
    let source = r#"
namespace Assumptions
axiom accepted : True
axiom rejected : True
end Assumptions
theorem allowed : True := Assumptions.accepted
theorem mixed : True ∧ True := ⟨Assumptions.accepted, Assumptions.rejected⟩
"#;
    let run = leankeel_in(&dir, &["source", "check-source", "--source", source], "");
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    assert_eq!(rules(&report), ["leankeel.nonStandardAxiom"]);
    assert_eq!(
        report["Diagnostics"][0]["Message"],
        "Declaration 'mixed' depends on disallowed axioms: Assumptions.rejected."
    );

    std::fs::write(dir.join("leankeel.toml"), format!("{config}allowed = []\n")).unwrap();
    let run = leankeel_in(&dir, &["source", "check-source", "--source", source], "");
    assert_eq!(run.code, 254);
    assert!(run.stderr.contains("unknown field"), "{}", run.stderr);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn an_error_is_denied_and_exits_254() {
    let run = leankeel(&[
        "source",
        "check-source",
        "--source",
        "def broken : Nat := \"text\"\n",
    ]);
    assert_eq!(run.code, 254);
    let report = run.json();
    assert_eq!(report["Diagnostics"][0]["Level"], "deny");
    assert_eq!(report["Diagnostics"][0]["Severity"], "error");
    assert_eq!(report["Summary"]["Deny"], 1);
}

#[test]
fn warnings_exit_zero() {
    let run = leankeel(&["source", "check-source", "--source", UNUSED_VARIABLE]);
    assert_eq!(run.code, 0);
}

#[test]
fn configuration_sets_levels_fix_rules_and_lean_options() {
    let dir = workspace("config");
    std::fs::write(
        dir.join("leankeel.toml"),
        "[rules]\n\"linter.unusedVariables\" = \"deny\"\n\"linter.missingDocs\" = \"allow\"\nhasSorry = \"allow\"\n\n[fix]\nrules = [\"linter.unusedSimpArgs\"]\n\n[lean-options]\n\"linter.missingDocs\" = true\n",
    )
    .unwrap();
    let source = format!(
        "{UNUSED_VARIABLE}\ntheorem pending : 1 + 1 = 2 := by\n  sorry\n\n{UNUSED_SIMP_ARG}"
    );
    std::fs::write(dir.join("Sample.lean"), &source).unwrap();
    let run = leankeel_in(
        &dir,
        &["source", "check-source", "--file", "Sample.lean"],
        "",
    );
    assert_eq!(run.code, 254, "{}", run.stderr);
    let report = run.json();
    assert_eq!(
        rules(&report),
        [
            "linter.unusedVariables",
            "linter.unusedVariables",
            "linter.unusedSimpArgs",
            "linter.unusedSimpArgs"
        ]
    );
    assert_eq!(report["Diagnostics"][0]["Level"], "deny");
    assert_eq!(report["Path"], "Sample.lean");

    let run = leankeel_in(
        &dir,
        &["source", "fix-source", "--file", "Sample.lean", "--write"],
        "",
    );
    assert_eq!(run.code, 254);
    let written = std::fs::read_to_string(dir.join("Sample.lean")).unwrap();
    assert!(written.contains("simp [List.append_nil]\n"));
    assert!(written.contains("(x y : Nat)"));

    std::fs::write(
        dir.join("leankeel.toml"),
        "[lean-options]\n\"linter.missingDocs\" = true\n",
    )
    .unwrap();
    let run = leankeel_in(
        &dir,
        &[
            "source",
            "check-source",
            "--source",
            "def documented : Nat := 1\n",
        ],
        "",
    );
    assert_eq!(rules(&run.json()), ["linter.missingDocs"]);

    std::fs::write(dir.join("leankeel.toml"), "[rule]\nhasSorry = \"deny\"\n").unwrap();
    let run = leankeel_in(
        &dir,
        &["source", "check-source", "--file", "Sample.lean"],
        "",
    );
    assert_eq!(run.code, 254);
    assert!(run.stderr.contains("leankeel.toml"), "{}", run.stderr);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn stdin_and_text_output() {
    let run = leankeel_in(
        Path::new("."),
        &[
            "--output",
            "text",
            "source",
            "check-source",
            "--source",
            "file:///dev/stdin",
        ],
        UNUSED_SIMP_ARG,
    );
    assert_eq!(
        run.stdout,
        "<input>:2:25: warn [linter.unusedSimpArgs] This simp argument is unused: Nat.add_comm\n<input>:2:39: warn [linter.unusedSimpArgs] This simp argument is unused: Nat.mul_comm\n"
    );
    let run = leankeel_in(
        Path::new("."),
        &[
            "--output",
            "text",
            "source",
            "fix-source",
            "--source",
            "file:///dev/stdin",
        ],
        UNUSED_VARIABLE,
    );
    assert_eq!(
        run.stdout,
        "def first (x _y : Nat) : Nat :=\n  let _z := 3\n  x + 1\n"
    );
}

#[test]
fn lake_project_imports_options_and_paths() {
    let dir = workspace("project");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/project"),
        &dir,
    );
    let run = leankeel_in(&dir, &["source", "check-source", "--paths", "."], "");
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    let files = report["Files"].as_array().unwrap();
    let paths: Vec<_> = files.iter().map(|f| f["Path"].as_str().unwrap()).collect();
    assert_eq!(
        paths,
        ["./Keel/Basic.lean", "./Keel/Use.lean", "./Keel.lean"]
    );
    assert_eq!(rules(&files[0]), ["linter.missingDocs"]);
    assert_eq!(
        rules(&files[1]),
        ["linter.unusedVariables", "Lean.Linter.deprecatedAttr"]
    );
    assert_eq!(report["Summary"]["Warn"], 3);

    let run = leankeel_in(
        &dir,
        &["source", "fix-source", "--paths", "Keel", "--write"],
        "",
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(run.json()["Summary"]["Applied"], 2);
    assert_eq!(
        std::fs::read_to_string(dir.join("Keel/Use.lean")).unwrap(),
        "import Keel.Basic\n\n/-- Uses the current name. -/\ndef useKeel (n _m : Nat) : Nat := Keel.draft n\n"
    );
    let run = leankeel_in(
        &dir,
        &[
            "--output",
            "table",
            "source",
            "check-source",
            "--paths",
            "Keel",
        ],
        "",
    );
    assert_eq!(
        run.stdout,
        "Deny\tWarn\tApplied\tRejected\tPath\n0\t1\t0\t0\tKeel/Basic.lean\n0\t0\t0\t0\tKeel/Use.lean\n"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn overlapping_path_inputs_are_checked_once_even_when_a_path_is_missing() {
    let dir = workspace("paths-overlap");
    std::fs::create_dir(dir.join("Sub")).unwrap();
    std::fs::write(dir.join("Main.lean"), UNUSED_VARIABLE).unwrap();
    std::fs::write(dir.join("Sub/Other.lean"), "def other : Nat := 1\n").unwrap();
    std::fs::write(dir.join(".Hidden.lean"), UNUSED_VARIABLE).unwrap();
    std::os::unix::fs::symlink("Main.lean", dir.join("Alias.lean")).unwrap();
    let run = leankeel_in(
        &dir,
        &[
            "source",
            "check-source",
            "--paths",
            "Sub/Other.lean",
            "Missing.lean",
            ".",
            "./Main.lean",
        ],
        "",
    );
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    let files = report["Files"].as_array().unwrap();
    let paths: Vec<_> = files.iter().map(|f| f["Path"].as_str().unwrap()).collect();
    assert_eq!(paths, ["Sub/Other.lean", "Missing.lean", "./Main.lean"]);
    assert!(files[1]["Error"].is_string());
    assert!(run.stderr.contains("Missing.lean"), "{}", run.stderr);
    assert_eq!(report["Summary"]["Warn"], 2);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn fix_check_reports_verified_changes_without_writing() {
    let dir = workspace("fix-check");
    let file = dir.join("Sample.lean");
    std::fs::write(&file, UNUSED_VARIABLE).unwrap();

    for input in ["--file", "--paths"] {
        let run = leankeel_in(
            &dir,
            &["source", "fix-source", input, "Sample.lean", "--check"],
            "",
        );
        assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
        let report = run.json();
        let result = if input == "--paths" {
            &report["Files"][0]
        } else {
            &report
        };
        assert_eq!(result["Changed"], true);
        assert_eq!(report["Summary"]["Applied"], 2);
        assert_eq!(std::fs::read_to_string(&file).unwrap(), UNUSED_VARIABLE);
    }

    let run = leankeel_in(
        &dir,
        &[
            "source",
            "fix-source",
            "--file",
            "Sample.lean",
            "--check",
            "--write",
        ],
        "",
    );
    assert_eq!(run.code, 252, "{}", run.stderr);
    assert_eq!(std::fs::read_to_string(&file).unwrap(), UNUSED_VARIABLE);

    let run = leankeel(&["source", "fix-source", "--source", SHADOWING_FIX, "--check"]);
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(run.json()["Changed"], false);
    assert_eq!(run.json()["Summary"]["Rejected"], 1);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_missing_file_is_an_input_error() {
    let run = leankeel(&["source", "check-source", "--file", "/nonexistent/A.lean"]);
    assert_eq!(run.code, 254);
    assert!(run.stderr.contains("/nonexistent/A.lean"));
}

#[test]
fn grammar_errors_exit_252() {
    assert_eq!(leankeel(&["source", "check-source"]).code, 252);
    assert_eq!(leankeel(&["source", "check-source", "A.lean"]).code, 252);
    assert_eq!(
        leankeel(&["source", "check-source", "--source", "", "--check"]).code,
        252
    );
    let run = leankeel(&["source", "check-source", "--source", "", "--write"]);
    assert_eq!(run.code, 252);
    let run = leankeel(&[
        "source",
        "check-source",
        "--source",
        "",
        "--rules",
        "hasSorry",
    ]);
    assert_eq!(run.code, 252);
    assert_eq!(leankeel(&["--version"]).code, 0);
    assert_eq!(leankeel(&["source", "help"]).code, 0);
}

#[test]
fn rules_are_listed() {
    let report = leankeel(&["rule", "list-rules"]).json();
    let listed = report["Rules"].as_array().unwrap();
    let rule = listed
        .iter()
        .find(|r| r["Rule"] == "Lean.Linter.deprecatedAttr")
        .unwrap();
    assert_eq!(rule["LeanOption"], "linter.deprecated");
    assert_eq!(rule["DefaultLevel"], "warn");
    assert_eq!(rule["Fix"], "default");
    for id in PROOF_HYGIENE_RULES {
        let rule = listed.iter().find(|r| r["Rule"] == *id).unwrap();
        assert_eq!(rule["DefaultLevel"], "allow");
        assert_eq!(rule["Fix"], "none");
        assert!(rule["LeanOption"].is_null());
    }
}

#[test]
fn check_and_fix_warn_about_a_configured_rule_without_a_fix() {
    let dir = workspace("fix-rules-warning");
    std::fs::write(dir.join("leankeel.toml"), "[fix]\nrules = [\"hasSorry\"]\n").unwrap();
    for command in ["check-source", "fix-source"] {
        let run = leankeel_in(
            &dir,
            &["source", command, "--source", "def one : Nat := 1\n"],
            "",
        );
        assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
        assert_eq!(
            run.stderr
                .matches("selecting hasSorry has no effect: it has no fix")
                .count(),
            1,
            "{command}: {}",
            run.stderr
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn an_unknown_lean_option_is_an_input_error() {
    let dir = workspace("option");
    std::fs::write(
        dir.join("leankeel.toml"),
        "[lean-options]\n\"linter.noSuchLinter\" = true\n",
    )
    .unwrap();
    let run = leankeel_in(
        &dir,
        &["source", "check-source", "--source", "def one : Nat := 1\n"],
        "",
    );
    assert_eq!(run.code, 254, "{}", run.stdout);
    assert!(run.stderr.contains("linter.noSuchLinter"), "{}", run.stderr);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_failed_import_is_a_denied_diagnostic() {
    let run = leankeel(&[
        "source",
        "check-source",
        "--source",
        "import No.Such.Module\n",
    ]);
    assert_eq!(run.code, 254);
    let report = run.json();
    assert_eq!(report["Diagnostics"][0]["Severity"], "error");
    assert_eq!(report["Diagnostics"][0]["Level"], "deny");
}

#[test]
fn readme_example() {
    let dir = workspace("readme");
    let sample = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/Sample.lean");
    std::fs::copy(sample, dir.join("Sample.lean")).unwrap();
    let args = [
        "--output",
        "text",
        "source",
        "check-source",
        "--file",
        "Sample.lean",
    ];
    let run = leankeel_in(&dir, &args, "");
    assert_eq!(
        run.stdout,
        "Sample.lean:1:17: warn [linter.unusedVariables] Variable name `y` is not explicitly referenced.\nSample.lean:7:39: warn [Lean.Linter.deprecatedAttr] `oldAddComm` has been deprecated: Use `Nat.add_comm` instead\nSample.lean:10:25: warn [linter.unusedSimpArgs] This simp argument is unused: Nat.add_comm\n"
    );
    let args = [
        "--output",
        "table",
        "source",
        "fix-source",
        "--paths",
        "Sample.lean",
        "--write",
    ];
    let run = leankeel_in(&dir, &args, "");
    assert_eq!(run.code, 0, "{}", run.stderr);
    assert_eq!(
        run.stdout,
        "Deny\tWarn\tApplied\tRejected\tPath\n0\t0\t3\t0\tSample.lean\n"
    );
    let fixed = std::fs::read_to_string(dir.join("Sample.lean")).unwrap();
    assert_eq!(
        fixed,
        "def unusedArg (x _y : Nat) : Nat :=\n  x + 1\n\n@[deprecated Nat.add_comm (since := \"2026-01-01\")]\ntheorem oldAddComm (a b : Nat) : a + b = b + a := Nat.add_comm a b\n\nexample (a b : Nat) : a + b = b + a := Nat.add_comm a b\n\nexample (xs : List Nat) : xs ++ [] = xs := by\n  simp [List.append_nil]\n"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn unnecessary_simpa_becomes_simp() {
    let source = "example (xs : List Nat) : xs ++ [] = xs := by\n  simpa\n";
    assert_eq!(rules(&check(source)), ["linter.unnecessarySimpa"]);
    let fixed = fix(source, &[]);
    assert_eq!(
        fixed["Source"],
        "example (xs : List Nat) : xs ++ [] = xs := by\n  simp\n"
    );
    assert_eq!(fixed["Diagnostics"], serde_json::json!([]));
    let needed = "example (a b : Nat) (h : a = b) : a + 0 = b := by\n  simpa using h\n";
    assert_eq!(rules(&check(needed)), Vec::<&str>::new());
}

#[test]
fn a_linter_defined_by_the_project_is_a_rule_with_a_fix() {
    let dir = workspace("extension");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/extension"),
        &dir,
    );
    let run = leankeel_in(
        &dir,
        &["source", "check-source", "--file", "Ext/Use.lean"],
        "",
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    assert_eq!(rules(&report), ["linter.ext.retired", "linter.ext.retired"]);
    assert_eq!(
        report["Diagnostics"][0]["Fixes"][0]["NewText"],
        "Ext.current"
    );

    let args = ["source", "fix-source", "--file", "Ext/Use.lean", "--write"];
    let run = leankeel_in(&dir, &args, "");
    assert_eq!(run.json()["Changed"], false);
    let args = [
        "source",
        "fix-source",
        "--file",
        "Ext/Use.lean",
        "--write",
        "--rules",
        "linter.ext.retired",
    ];
    let run = leankeel_in(&dir, &args, "");
    assert_eq!(run.json()["Summary"]["Applied"], 2);
    assert_eq!(
        std::fs::read_to_string(dir.join("Ext/Use.lean")).unwrap(),
        "import Ext.Lint\n\ndef twice : Nat := Ext.current + Ext.current\n"
    );
    let run = leankeel_in(
        &dir,
        &["source", "check-source", "--file", "Ext/Use.lean"],
        "",
    );
    assert_eq!(rules(&run.json()), Vec::<&str>::new());
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn files_of_the_module_system_are_checked_and_fixed() {
    let source = "module\n\npublic def first (x y : Nat) : Nat := x\n";
    assert_eq!(rules(&check(source)), ["linter.unusedVariables"]);
    assert_eq!(
        fix(source, &[])["Source"],
        "module\n\npublic def first (x _y : Nat) : Nat := x\n"
    );

    let dir = workspace("modules");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/extension"),
        &dir,
    );
    let args = [
        "source",
        "fix-source",
        "--paths",
        "Ext/ModBase.lean",
        "Ext/ModUse.lean",
        "--write",
    ];
    let run = leankeel_in(&dir, &args, "");
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    assert_eq!(report["Summary"]["Applied"], 1);
    assert_eq!(report["Summary"]["Warn"], 0);
    assert_eq!(
        std::fs::read_to_string(dir.join("Ext/ModUse.lean")).unwrap(),
        "module\n\npublic import Ext.ModBase\n\npublic def Ext.skip (n _m : Nat) : Nat := Ext.next n\n"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn crlf_source_is_fixed_at_the_right_offsets() {
    let source = "-- 日本語 γ 🌊\r\ndef f (α y : Nat) : Nat := α";
    let report = check(source);
    let offset = source.find('y').unwrap();
    assert_eq!(report["Diagnostics"][0]["Range"]["Start"]["Offset"], offset);
    assert_eq!(
        report["Diagnostics"][0]["Fixes"][0]["Range"]["Start"]["Offset"],
        offset
    );
    let fixed = fix(source, &[]);
    assert_eq!(
        fixed["Source"],
        "-- 日本語 γ 🌊\r\ndef f (α _y : Nat) : Nat := α"
    );
    assert_eq!(fixed["Applied"].as_array().unwrap().len(), 1);
    assert_eq!(fixed["Applied"][0]["Range"]["Start"]["Offset"], offset);
    assert_eq!(fixed["Diagnostics"], serde_json::json!([]));

    // Multi-line fix on CRLF source preserves CRLF line endings without bare LF mixing.
    let dir = workspace("crlf-multiline");
    let multiline_adapter = write_fake_adapter(
        &dir,
        "multiline-crlf.sh",
        "IFS= read -r req\nif printf '%s' \"$req\" | grep -q 'oldCall'; then\n  printf '%s\\n' '{\"ProtocolVersion\":1,\"Axioms\":[],\"Messages\":[{\"Kind\":\"Lean.Linter.deprecatedAttr\",\"Severity\":\"warning\",\"Start\":{\"Line\":2,\"Column\":15,\"Offset\":0},\"End\":{\"Line\":2,\"Column\":22,\"Offset\":0},\"Message\":\"deprecated\",\"Text\":\"deprecated\",\"Fixes\":[{\"Title\":\"Try this\",\"NewText\":\"newCall\\n  arg\",\"Start\":{\"Line\":2,\"Column\":15,\"Offset\":0},\"End\":{\"Line\":2,\"Column\":22,\"Offset\":0}}]}]}'\nelse\n  printf '%s\\n' '{\"ProtocolVersion\":1,\"Axioms\":[],\"Messages\":[]}'\nfi",
    );
    let crlf_multi = "-- header\r\ndef x : Nat := oldCall\r\n";
    let run = leankeel_with_adapter(
        &dir,
        &multiline_adapter,
        &["source", "fix-source", "--source", crlf_multi],
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(
        run.json()["Source"],
        "-- header\r\ndef x : Nat := newCall\r\n  arg\r\n"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn paths_report_an_internal_failure_with_255() {
    let output = leankeel_command()
        .args([
            "source",
            "check-source",
            "--paths",
            "tests/fixtures/missing.lean",
            "tests/fixtures/Sample.lean",
        ])
        .env("LEANKEEL_ADAPTER", "/nonexistent/leankeel-adapter")
        .output()
        .unwrap();
    let run = Run {
        code: output.status.code().unwrap(),
        stdout: String::from_utf8(output.stdout).unwrap(),
        stderr: String::from_utf8(output.stderr).unwrap(),
    };
    assert_eq!(run.code, 255, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    assert_eq!(report["Files"][0]["Path"], "tests/fixtures/missing.lean");
    assert!(report["Files"][0]["Error"].is_string());
    assert_eq!(report["Files"][1]["Path"], "tests/fixtures/Sample.lean");
    assert!(report["Files"][1]["Error"].is_string());
}

fn write_fake_adapter(dir: &Path, name: &str, body: &str) -> PathBuf {
    use std::os::unix::fs::PermissionsExt;
    let tmp = dir.join(format!(".{name}.tmp"));
    let target = dir.join(name);
    std::fs::write(&tmp, format!("#!/bin/sh\n{body}\n")).unwrap();
    std::fs::set_permissions(&tmp, std::fs::Permissions::from_mode(0o755)).unwrap();
    std::fs::rename(&tmp, &target).unwrap();
    target
}

fn leankeel_with_adapter(dir: &Path, adapter: &Path, args: &[&str]) -> Run {
    let output = leankeel_command()
        .args(args)
        .current_dir(dir)
        .env("LEANKEEL_ADAPTER", adapter)
        .output()
        .unwrap();
    Run {
        code: output.status.code().unwrap(),
        stdout: String::from_utf8(output.stdout).unwrap(),
        stderr: String::from_utf8(output.stderr).unwrap(),
    }
}

#[test]
fn stdout_noise_in_extension_does_not_corrupt_adapter_json() {
    let dir = workspace("stdout-noise");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/extension"),
        &dir,
    );
    std::fs::write(
        dir.join("Ext/Noisy.lean"),
        "initialize IO.println \"initializer stdout noise\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("Ext/Check.lean"),
        "import Lean\nimport Ext.Noisy\n#eval IO.println \"eval stdout noise\"\nrun_cmd Lean.Elab.Command.liftCoreM (show Lean.CoreM Unit from IO.println \"runcmd stdout noise\")\ndef noisyFn (x y : Nat) : Nat := x\n",
    )
    .unwrap();

    let run = leankeel_in(
        &dir,
        &["source", "check-source", "--file", "Ext/Check.lean"],
        "",
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(rules(&run.json()), ["linter.unusedVariables"]);

    let run = leankeel_in(
        &dir,
        &[
            "source",
            "fix-source",
            "--file",
            "Ext/Check.lean",
            "--write",
        ],
        "",
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(run.json()["Summary"]["Applied"], 1);
    assert!(
        std::fs::read_to_string(dir.join("Ext/Check.lean"))
            .unwrap()
            .contains("def noisyFn (x _y : Nat) : Nat := x")
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn protocol_version_and_hygiene_rules_are_verified() {
    let dir = workspace("protocol-version");
    let wrong_version = write_fake_adapter(
        &dir,
        "wrong-version.sh",
        "read -r _request\nprintf '%s\\n' '{\"ProtocolVersion\":2,\"Axioms\":[],\"Messages\":[]}'",
    );
    let run = leankeel_with_adapter(
        &dir,
        &wrong_version,
        &["source", "check-source", "--source", "def a : Nat := 1\n"],
    );
    assert_eq!(run.code, 255, "{}\n{}", run.stdout, run.stderr);
    assert!(
        run.stderr.contains("protocol version"),
        "unexpected stderr: {}",
        run.stderr
    );

    let missing_hygiene = write_fake_adapter(
        &dir,
        "missing-hygiene.sh",
        "read -r _request\nprintf '%s\\n' '{\"ProtocolVersion\":1,\"Axioms\":[],\"Messages\":[]}'",
    );
    std::fs::write(
        dir.join("leankeel.toml"),
        "[rules]\n\"leankeel.customAxiom\" = \"warn\"\n",
    )
    .unwrap();
    let run = leankeel_with_adapter(
        &dir,
        &missing_hygiene,
        &["source", "check-source", "--source", "def a : Nat := 1\n"],
    );
    assert_eq!(run.code, 255, "{}\n{}", run.stdout, run.stderr);
    assert!(
        run.stderr.contains("HygieneRules"),
        "unexpected stderr: {}",
        run.stderr
    );
    std::fs::remove_file(dir.join("leankeel.toml")).unwrap();

    let project_dir = dir.join("proj");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/project"),
        &project_dir,
    );
    let inspect_parent = write_fake_adapter(
        &dir,
        "inspect-parent.sh",
        "if [ \"$1\" = --lean-version ]; then echo 4.37.1; exit; fi\nread -r _request\nparent=$(basename \"$(ps -o comm= -p $PPID 2>/dev/null | tr -d '[:space:]')\")\nprintf '{\"ProtocolVersion\":1,\"Axioms\":[],\"Messages\":[{\"Kind\":\"test.env\",\"Severity\":\"warning\",\"Start\":{\"Line\":1,\"Column\":0,\"Offset\":0},\"End\":{\"Line\":1,\"Column\":0,\"Offset\":0},\"Message\":\"parent=%s lean_path=%s\",\"Text\":\"parent=%s\",\"Fixes\":[]},{\"Kind\":\"test.env\",\"Severity\":\"warning\",\"Start\":{\"Line\":1,\"Column\":0,\"Offset\":0},\"End\":{\"Line\":1,\"Column\":0,\"Offset\":0},\"Message\":\"alpha\",\"Text\":\"alpha\",\"Fixes\":[]}]}' \"$parent\" \"${LEAN_PATH:+set}\" \"$parent\"",
    );
    let run = leankeel_with_adapter(
        &project_dir,
        &inspect_parent,
        &["source", "check-source", "--source", "def a : Nat := 1\n"],
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    let diagnostics = report["Diagnostics"].as_array().unwrap();
    assert_eq!(diagnostics.len(), 2);
    assert_eq!(diagnostics[0]["Message"], "alpha");
    let second = diagnostics[1]["Message"].as_str().unwrap();
    assert!(second.contains("parent=leankeel"), "{second}");
    assert!(second.contains("lean_path=set"), "{second}");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn hygiene_order_is_deterministic_and_trace_hints_are_stripped() {
    let trace_source = "import Lean\nopen Lean in\nrun_cmd logWarning (.trace { cls := `test } (m!\"header\" ++ .tagged `hint m!\" hidden1\") #[m!\"child\" ++ .tagged `hint m!\" hidden2\"])\n";
    let text_run = leankeel(&[
        "--output",
        "text",
        "source",
        "check-source",
        "--source",
        trace_source,
    ]);
    assert_eq!(text_run.code, 0, "{}\n{}", text_run.stdout, text_run.stderr);
    assert!(!text_run.stdout.contains("hidden1"), "{}", text_run.stdout);
    assert!(!text_run.stdout.contains("hidden2"), "{}", text_run.stdout);
    let json_report = check(trace_source);
    let raw_msg = json_report["Diagnostics"][0]["Message"].as_str().unwrap();
    assert!(
        raw_msg.contains("hidden1") && raw_msg.contains("hidden2"),
        "{raw_msg}"
    );

    let dir = workspace("hygiene-diamond");
    std::fs::write(
        dir.join("leankeel.toml"),
        "[rules]\n\"leankeel.nonStandardAxiom\" = \"warn\"\n[axioms]\nallow = []\n",
    )
    .unwrap();
    let diamond = "axiom rootAx : True\ntheorem branchB : True := rootAx\ntheorem branchC : True := rootAx\ntheorem leafA : True ∧ True := ⟨branchB, branchC⟩\n";
    let run = leankeel_in(&dir, &["source", "check-source", "--source", diamond], "");
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    let messages: Vec<_> = report["Diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .map(|d| d["Message"].as_str().unwrap())
        .collect();
    assert_eq!(
        messages,
        [
            "Declaration 'branchB' depends on disallowed axioms: rootAx.",
            "Declaration 'branchC' depends on disallowed axioms: rootAx.",
            "Declaration 'leafA' depends on disallowed axioms: rootAx.",
        ]
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn write_atomic_preserves_permissions_symlinks_and_detects_concurrent_edits() {
    use std::os::unix::fs::PermissionsExt;
    let dir = workspace("write-atomic");
    let real = dir.join("Real.lean");
    let link = dir.join("Link.lean");
    std::fs::write(&real, UNUSED_VARIABLE).unwrap();
    std::fs::set_permissions(&real, std::fs::Permissions::from_mode(0o750)).unwrap();
    std::os::unix::fs::symlink(&real, &link).unwrap();

    let run = leankeel_in(
        &dir,
        &["source", "fix-source", "--file", "Link.lean", "--write"],
        "",
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert!(
        std::fs::symlink_metadata(&link)
            .unwrap()
            .file_type()
            .is_symlink()
    );
    assert_eq!(
        std::fs::metadata(&real).unwrap().permissions().mode() & 0o777,
        0o750
    );
    assert_eq!(
        std::fs::read_to_string(&real).unwrap(),
        "def first (x _y : Nat) : Nat :=\n  let _z := 3\n  x + 1\n"
    );
    let leftovers: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .filter(|name| name.contains(".tmp"))
        .collect();
    assert!(leftovers.is_empty(), "leftover temp files: {leftovers:?}");

    // Concurrent external edit during analysis must abort write with exit code 254.
    let target = dir.join("Concurrent.lean");
    std::fs::write(&target, "def f (x y : Nat) : Nat := x\n").unwrap();
    let mutating_adapter = write_fake_adapter(
        &dir,
        "mutating-adapter.sh",
        &format!(
            "IFS= read -r req\nif printf '%s' \"$req\" | grep -q '(x y : Nat)'; then\n  printf 'def f : Nat := 999\\n' > '{}'\n  printf '%s\\n' '{{\"ProtocolVersion\":1,\"Axioms\":[],\"Messages\":[{{\"Kind\":\"linter.unusedVariables\",\"Severity\":\"warning\",\"Start\":{{\"Line\":1,\"Column\":9,\"Offset\":9}},\"End\":{{\"Line\":1,\"Column\":10,\"Offset\":10}},\"Message\":\"unused\",\"Text\":\"unused\",\"Fixes\":[{{\"Title\":\"Try this: _y\",\"NewText\":\"_y\",\"Start\":{{\"Line\":1,\"Column\":9,\"Offset\":9}},\"End\":{{\"Line\":1,\"Column\":10,\"Offset\":10}}}}]}}]}}'\nelse\n  printf '%s\\n' '{{\"ProtocolVersion\":1,\"Axioms\":[],\"Messages\":[]}}'\nfi",
            target.display()
        ),
    );
    let run = leankeel_with_adapter(
        &dir,
        &mutating_adapter,
        &[
            "source",
            "fix-source",
            "--file",
            "Concurrent.lean",
            "--write",
        ],
    );
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    assert!(
        run.stderr.contains("changed on disk"),
        "unexpected stderr: {}",
        run.stderr
    );
    assert_eq!(
        std::fs::read_to_string(&target).unwrap(),
        "def f : Nat := 999\n"
    );

    // Also verify --paths --write cleans up temp files and preserves permissions.
    let batch_file = dir.join("Batch.lean");
    std::fs::write(&batch_file, UNUSED_VARIABLE).unwrap();
    std::fs::set_permissions(&batch_file, std::fs::Permissions::from_mode(0o640)).unwrap();
    let run = leankeel_in(
        &dir,
        &["source", "fix-source", "--paths", "Batch.lean", "--write"],
        "",
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(
        std::fs::metadata(&batch_file).unwrap().permissions().mode() & 0o777,
        0o640
    );

    // Read-only parent directory fails cleanly with 254 and leaves target file intact.
    let ro_dir = dir.join("readonly");
    std::fs::create_dir(&ro_dir).unwrap();
    let ro_file = ro_dir.join("Protected.lean");
    std::fs::write(&ro_file, UNUSED_VARIABLE).unwrap();
    std::fs::set_permissions(&ro_dir, std::fs::Permissions::from_mode(0o555)).unwrap();
    let noop_fix_adapter = write_fake_adapter(
        &dir,
        "ro-fix.sh",
        "IFS= read -r req\nif printf '%s' \"$req\" | grep -q '(x y : Nat)'; then\n  printf '%s\\n' '{\"ProtocolVersion\":1,\"Axioms\":[],\"Messages\":[{\"Kind\":\"linter.unusedVariables\",\"Severity\":\"warning\",\"Start\":{\"Line\":1,\"Column\":13,\"Offset\":13},\"End\":{\"Line\":1,\"Column\":14,\"Offset\":14},\"Message\":\"unused\",\"Text\":\"unused\",\"Fixes\":[{\"Title\":\"Try this: _y\",\"NewText\":\"_y\",\"Start\":{\"Line\":1,\"Column\":13,\"Offset\":13},\"End\":{\"Line\":1,\"Column\":14,\"Offset\":14}}]}]}'\nelse\n  printf '%s\\n' '{\"ProtocolVersion\":1,\"Axioms\":[],\"Messages\":[]}'\nfi",
    );
    let run = leankeel_with_adapter(
        &dir,
        &noop_fix_adapter,
        &[
            "source",
            "fix-source",
            "--file",
            "readonly/Protected.lean",
            "--write",
        ],
    );
    std::fs::set_permissions(&ro_dir, std::fs::Permissions::from_mode(0o755)).unwrap();
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(std::fs::read_to_string(&ro_file).unwrap(), UNUSED_VARIABLE);

    // Long multibyte filename near NAME_MAX (255 bytes) truncates temp prefix cleanly.
    let long_name = format!("{}.lean", "あ".repeat(80));
    let long_file = dir.join(&long_name);
    std::fs::write(&long_file, UNUSED_VARIABLE).unwrap();
    let run = leankeel_with_adapter(
        &dir,
        &noop_fix_adapter,
        &["source", "fix-source", "--file", &long_name, "--write"],
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert!(
        std::fs::read_to_string(&long_file)
            .unwrap()
            .contains("(x _y : Nat)")
    );

    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn invalid_project_dir_exits_254_and_missing_adapter_explains_setup() {
    let dir = workspace("project-dir");
    let file = dir.join("Sample.lean");
    std::fs::write(&file, "def a : Nat := 1\n").unwrap();

    let missing_proj = dir.join("no-such-project");
    let run = leankeel_in(
        &dir,
        &[
            "source",
            "check-source",
            "--file",
            "Sample.lean",
            "--project-dir",
            missing_proj.to_str().unwrap(),
        ],
        "",
    );
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    assert!(
        run.stderr.contains("no-such-project"),
        "expected path in stderr: {}",
        run.stderr
    );

    // Passing a regular file instead of a directory to --project-dir also exits 254.
    let run = leankeel_in(
        &dir,
        &[
            "source",
            "check-source",
            "--file",
            "Sample.lean",
            "--project-dir",
            file.to_str().unwrap(),
        ],
        "",
    );
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    assert!(
        run.stderr.contains("Sample.lean") && run.stderr.contains("not a directory"),
        "unexpected stderr: {}",
        run.stderr
    );

    // Unset LEANKEEL_ADAPTER exits 255 and tells the user how to build/configure it.
    let output = leankeel_command()
        .args(["source", "check-source", "--source", "def a : Nat := 1\n"])
        .current_dir(&dir)
        .env_remove("LEANKEEL_ADAPTER")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(255));
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(stderr.contains("LEANKEEL_ADAPTER"), "{stderr}");
    assert!(stderr.contains("make -C native build"), "{stderr}");
    assert!(stderr.contains("Nix"), "{stderr}");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn invalid_config_with_paths_is_reported_once() {
    let dir = workspace("config-cache");
    std::fs::write(dir.join("A.lean"), "def a : Nat := 1\n").unwrap();
    std::fs::write(dir.join("B.lean"), "def b : Nat := 2\n").unwrap();
    let bad_cfg = dir.join("bad.toml");
    std::fs::write(&bad_cfg, "[unknown_section]\nx = 1\n").unwrap();

    let run = leankeel_in(
        &dir,
        &[
            "source",
            "check-source",
            "--config",
            "bad.toml",
            "--paths",
            "A.lean",
            "B.lean",
        ],
        "",
    );
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(
        run.stderr.matches("bad.toml").count(),
        1,
        "expected error once on stderr: {}",
        run.stderr
    );

    // Auto-discovered broken leankeel.toml across multiple files is also reported once on stderr.
    std::fs::write(dir.join("leankeel.toml"), "[unknown_section]\nx = 1\n").unwrap();
    let run = leankeel_in(
        &dir,
        &["source", "check-source", "--paths", "A.lean", "B.lean"],
        "",
    );
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(
        run.stderr.matches("leankeel.toml").count(),
        1,
        "expected auto-discovered config error once on stderr: {}",
        run.stderr
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn flag_overrides_conflicts_and_broken_pipe_follow_cli_contract() {
    // 1. BrokenPipe on stdout exits 0 without panicking (no exit code 101).
    for args in [
        &["--output", "table", "rule", "list-rules"][..],
        &["--output", "json", "rule", "list-rules"][..],
    ] {
        let mut child = leankeel_command()
            .args(args)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        drop(child.stdout.take());
        let output = child.wait_with_output().unwrap();
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(0), "stderr: {stderr}");
        assert!(!stderr.contains("panicked"), "stderr: {stderr}");
    }

    // 2. Boolean flag pairs (--write/--no-write, --check/--no-check) use effective values.
    let dir = workspace("flags");
    let file = dir.join("Sample.lean");
    std::fs::write(&file, UNUSED_VARIABLE).unwrap();
    let quick_adapter = write_fake_adapter(
        &dir,
        "quick-fix.sh",
        "IFS= read -r req\nif printf '%s' \"$req\" | grep -q '(x y : Nat)'; then\n  printf '%s\\n' '{\"ProtocolVersion\":1,\"Axioms\":[],\"Messages\":[{\"Kind\":\"linter.unusedVariables\",\"Severity\":\"warning\",\"Start\":{\"Line\":1,\"Column\":13,\"Offset\":13},\"End\":{\"Line\":1,\"Column\":14,\"Offset\":14},\"Message\":\"unused\",\"Text\":\"unused\",\"Fixes\":[{\"Title\":\"Try this: _y\",\"NewText\":\"_y\",\"Start\":{\"Line\":1,\"Column\":13,\"Offset\":13},\"End\":{\"Line\":1,\"Column\":14,\"Offset\":14}}]}]}'\nelse\n  printf '%s\\n' '{\"ProtocolVersion\":1,\"Axioms\":[],\"Messages\":[]}'\nfi",
    );

    // --write --no-write --check resolves to check=true, write=false (allowed, exits 254 on change).
    let run = leankeel_with_adapter(
        &dir,
        &quick_adapter,
        &[
            "source",
            "fix-source",
            "--file",
            "Sample.lean",
            "--write",
            "--no-write",
            "--check",
        ],
    );
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(std::fs::read_to_string(&file).unwrap(), UNUSED_VARIABLE);

    // --check --no-check --write resolves to check=false, write=true (allowed, writes fix).
    let run = leankeel_with_adapter(
        &dir,
        &quick_adapter,
        &[
            "source",
            "fix-source",
            "--file",
            "Sample.lean",
            "--check",
            "--no-check",
            "--write",
        ],
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert!(
        std::fs::read_to_string(&file)
            .unwrap()
            .contains("(x _y : Nat)")
    );

    // Effective conflicts still exit 252.
    let run = leankeel_with_adapter(
        &dir,
        &quick_adapter,
        &[
            "source",
            "fix-source",
            "--file",
            "Sample.lean",
            "--write",
            "--check",
        ],
    );
    assert_eq!(run.code, 252, "{}\n{}", run.stdout, run.stderr);

    let run = leankeel_with_adapter(
        &dir,
        &quick_adapter,
        &[
            "source",
            "fix-source",
            "--source",
            UNUSED_VARIABLE,
            "--write",
        ],
    );
    assert_eq!(run.code, 252, "{}\n{}", run.stdout, run.stderr);

    // --source with --write --no-write is allowed (effective write is false).
    let run = leankeel_with_adapter(
        &dir,
        &quick_adapter,
        &[
            "source",
            "fix-source",
            "--source",
            UNUSED_VARIABLE,
            "--write",
            "--no-write",
        ],
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);

    // Also check BrokenPipe on `fix-source --output text` (raw write_stdout path).
    let mut child = leankeel_command()
        .args([
            "--output",
            "text",
            "source",
            "fix-source",
            "--source",
            UNUSED_VARIABLE,
        ])
        .current_dir(&dir)
        .env("LEANKEEL_ADAPTER", &quick_adapter)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    drop(child.stdout.take());
    let output = child.wait_with_output().unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert_eq!(output.status.code(), Some(0), "stderr: {stderr}");
    assert!(!stderr.contains("panicked"), "stderr: {stderr}");

    // Help strings include --no-check, --no-write, and --no-debug.
    let help = leankeel(&["source", "fix-source", "--help"]);
    assert_eq!(help.code, 0);
    assert!(help.stdout.contains("--no-check"), "{}", help.stdout);
    assert!(help.stdout.contains("--no-write"), "{}", help.stdout);
    assert!(help.stdout.contains("--no-debug"), "{}", help.stdout);

    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn proof_hygiene_detects_axioms_across_inductive_and_mutual_cycles() {
    let dir = workspace("hygiene-cycles");
    std::fs::write(
        dir.join("leankeel.toml"),
        "[rules]\n\"leankeel.nonStandardAxiom\" = \"deny\"\n",
    )
    .unwrap();

    // 1. Inductive constructor cycle: Bad -> Bad.mk1 (uses myAx) and Bad -> Bad.mk2 -> Bad.
    let inductive_source = r#"axiom myAx : Prop
inductive Bad : Prop where
  | mk1 : myAx -> Bad
  | mk2 : Bad
theorem fromMk2 : Bad := Bad.mk2
"#;
    let run = leankeel_in(
        &dir,
        &["source", "check-source", "--source", inductive_source],
        "",
    );
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    let messages: Vec<_> = report["Diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .map(|d| d["Message"].as_str().unwrap())
        .collect();
    for decl in ["Bad", "Bad.mk1", "Bad.mk2", "fromMk2"] {
        let expected = format!("Declaration '{decl}' depends on disallowed axioms: myAx.");
        assert!(
            messages.contains(&expected.as_str()),
            "missing '{expected}' in {messages:?}"
        );
    }

    // 2. Mutual inductive cycle (both constructor orders, multi-axiom 3-cycle) and downstream theorems.
    let mutual_source = r#"axiom myAx : Prop
axiom secondAx : Prop
mutual
  inductive A : Type where
    | mk : myAx -> A
    | mkB : B -> A
  inductive B : Type where
    | mkC : C -> B
  inductive C : Type where
    | mkA : A -> C
    | mk2 : secondAx -> C
end
theorem usesB (_h : Nonempty B) : True := trivial

mutual
  inductive MutA : Type where
    | mkB : MutB -> MutA
    | mkAx : myAx -> MutA
  inductive MutB : Type where
    | mkA : MutA -> MutB
end
theorem usesMutB (_h : Nonempty MutB) : True := trivial

inductive Rose : Type where
  | node : myAx -> List Rose -> Rose
  | empty : Rose
def emptyRose : Rose := Rose.empty
"#;
    let run = leankeel_in(
        &dir,
        &["source", "check-source", "--source", mutual_source],
        "",
    );
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    let messages: Vec<_> = report["Diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .map(|d| d["Message"].as_str().unwrap())
        .collect();
    for decl in [
        "A", "A.mk", "A.mkB", "B", "B.mkC", "C", "C.mkA", "C.mk2", "usesB",
    ] {
        let expected =
            format!("Declaration '{decl}' depends on disallowed axioms: myAx, secondAx.");
        assert!(
            messages.contains(&expected.as_str()),
            "missing '{expected}' in {messages:?}"
        );
    }
    for decl in [
        "MutA",
        "MutA.mkB",
        "MutA.mkAx",
        "MutB",
        "MutB.mkA",
        "usesMutB",
        "Rose",
        "Rose.node",
        "Rose.empty",
        "emptyRose",
    ] {
        let expected = format!("Declaration '{decl}' depends on disallowed axioms: myAx.");
        assert!(
            messages.contains(&expected.as_str()),
            "missing '{expected}' in {messages:?}"
        );
    }

    // 3. Clean mutual inductive without custom axioms produces zero diagnostics.
    let clean_mutual = r#"mutual
  inductive EvenTree : Type where
    | leaf : EvenTree
    | step : OddTree -> EvenTree
  inductive OddTree : Type where
    | step : EvenTree -> OddTree
end
theorem cleanTheorem (_h : Nonempty OddTree) : True := trivial
"#;
    let run = leankeel_in(
        &dir,
        &["source", "check-source", "--source", clean_mutual],
        "",
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(run.json()["Diagnostics"], serde_json::json!([]));

    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn non_bmp_same_line_offsets_and_default_fix_rules_emit_suggestions() {
    // Same-line non-BMP characters (𝕏 and 🌊: 4 UTF-8 bytes, 2 UTF-16 code units, 1 scalar each)
    // before the fixed token, plus all four default fix rules in one Lean invocation.
    let source = "def «𝕏🌊» (x y : Nat) : Nat := x\n@[deprecated Nat.add_comm (since := \"2026-01-01\")]\ntheorem oldComm (a b : Nat) : a + b = b + a := Nat.add_comm a b\nexample (a b : Nat) : a + b = b + a := oldComm a b\nexample (xs : List Nat) : xs ++ [] = xs := by\n  simp [List.append_nil, Nat.add_comm]\nexample (xs : List Nat) : xs ++ [] = xs := by\n  simpa\n";
    let report = check(source);
    let diagnostics = report["Diagnostics"].as_array().unwrap();
    assert_eq!(diagnostics.len(), 4, "{report}");

    let first = &diagnostics[0];
    assert_eq!(first["Rule"], "linter.unusedVariables");
    let expected_offset = source.find("y : Nat").unwrap();
    assert_eq!(first["Range"]["Start"]["Line"], 1);
    assert_eq!(first["Range"]["Start"]["Column"], 12);
    assert_eq!(first["Range"]["Start"]["Offset"], expected_offset);
    assert_eq!(
        first["Fixes"][0]["Range"]["Start"]["Offset"],
        expected_offset
    );
    assert_eq!(
        first["Fixes"][0]["Range"]["End"]["Offset"],
        expected_offset + 1
    );

    for expected_rule in [
        "linter.unusedVariables",
        "Lean.Linter.deprecatedAttr",
        "linter.unusedSimpArgs",
        "linter.unnecessarySimpa",
    ] {
        let diag = diagnostics
            .iter()
            .find(|d| d["Rule"] == expected_rule)
            .unwrap_or_else(|| panic!("missing diagnostic for {expected_rule}: {report}"));
        assert!(
            !diag["Fixes"].as_array().unwrap().is_empty(),
            "rule {expected_rule} returned empty Fixes: {diag}"
        );
    }

    let fixed = fix(source, &[]);
    assert_eq!(fixed["Changed"], true);
    assert_eq!(fixed["Applied"].as_array().unwrap().len(), 4);
    assert_eq!(fixed["Diagnostics"], serde_json::json!([]));
    assert!(
        fixed["Source"]
            .as_str()
            .unwrap()
            .starts_with("def «𝕏🌊» (x _y : Nat) : Nat := x\n")
    );
}

#[test]
fn fake_adapter_failures_and_cli_output_and_traversal_edges() {
    let dir = workspace("fake-and-cli-edges");

    // 1. rule list-rules with --output text and --output table (no adapter spawn).
    let text_rules = leankeel(&["--output", "text", "rule", "list-rules"]);
    assert_eq!(text_rules.code, 0);
    assert!(!text_rules.stdout.starts_with("Rule\tDefaultLevel\t"));
    assert!(
        text_rules
            .stdout
            .contains("linter.unusedVariables\twarn\tdefault\tlinter.unusedVariables\t")
    );

    let table_rules = leankeel(&["--output", "table", "rule", "list-rules"]);
    assert_eq!(table_rules.code, 0);
    assert!(
        table_rules
            .stdout
            .starts_with("Rule\tDefaultLevel\tFix\tLeanOption\tSummary\n")
    );
    assert_eq!(
        table_rules.stdout.lines().count(),
        text_rules.stdout.lines().count() + 1
    );

    // 2. Fake adapter: non-zero exit status and malformed JSON return exit code 255.
    let exit_fail = write_fake_adapter(
        &dir,
        "exit-fail.sh",
        "read -r _request\necho 'boom' >&2\nexit 7",
    );
    let run = leankeel_with_adapter(
        &dir,
        &exit_fail,
        &["source", "check-source", "--source", "def a : Nat := 1\n"],
    );
    assert_eq!(run.code, 255);
    assert!(run.stderr.contains("boom"), "{}", run.stderr);

    let bad_json = write_fake_adapter(
        &dir,
        "bad-json.sh",
        "read -r _request\nprintf '%s\\n' 'not-json'",
    );
    let run = leankeel_with_adapter(
        &dir,
        &bad_json,
        &["source", "check-source", "--source", "def a : Nat := 1\n"],
    );
    assert_eq!(run.code, 255);
    assert!(
        run.stderr.contains("invalid adapter output"),
        "{}",
        run.stderr
    );

    // 3. Single-input --output table, --source file://PATH, --debug / --no-debug, --no-write.
    let sample_file = dir.join("Input.lean");
    std::fs::write(&sample_file, "def f (x y : Nat) : Nat := x\n").unwrap();
    let warn_adapter = write_fake_adapter(
        &dir,
        "warn-adapter.sh",
        "IFS= read -r req\nif printf '%s' \"$req\" | grep -q '(x y : Nat)'; then\n  printf '%s\\n' '{\"ProtocolVersion\":1,\"Axioms\":[],\"Messages\":[{\"Kind\":\"linter.unusedVariables\",\"Severity\":\"warning\",\"Start\":{\"Line\":1,\"Column\":9,\"Offset\":9},\"End\":{\"Line\":1,\"Column\":10,\"Offset\":10},\"Message\":\"unused y\",\"Text\":\"unused y\",\"Fixes\":[{\"Title\":\"Try this: _y\",\"NewText\":\"_y\",\"Start\":{\"Line\":1,\"Column\":9,\"Offset\":9},\"End\":{\"Line\":1,\"Column\":10,\"Offset\":10}}]}]}'\nelse\n  printf '%s\\n' '{\"ProtocolVersion\":1,\"Axioms\":[],\"Messages\":[]}'\nfi",
    );

    let file_arg = format!("file://{}", sample_file.display());
    let table_single = leankeel_with_adapter(
        &dir,
        &warn_adapter,
        &[
            "--output",
            "table",
            "source",
            "check-source",
            "--source",
            &file_arg,
        ],
    );
    assert_eq!(table_single.code, 0, "{}", table_single.stderr);
    assert_eq!(
        table_single.stdout,
        "Level\tRule\tLine\tColumn\tFixes\tMessage\nwarn\tlinter.unusedVariables\t1\t9\t1\tunused y\n"
    );

    let debug_fix = leankeel_with_adapter(
        &dir,
        &warn_adapter,
        &[
            "--debug",
            "source",
            "fix-source",
            "--file",
            "Input.lean",
            "--no-write",
        ],
    );
    assert_eq!(debug_fix.code, 0);
    assert!(
        debug_fix
            .stderr
            .contains("leankeel: accepted 1 fixes together"),
        "{}",
        debug_fix.stderr
    );
    assert_eq!(
        std::fs::read_to_string(&sample_file).unwrap(),
        "def f (x y : Nat) : Nat := x\n"
    );

    let no_debug_fix = leankeel_with_adapter(
        &dir,
        &warn_adapter,
        &[
            "--debug",
            "--no-debug",
            "source",
            "fix-source",
            "--file",
            "Input.lean",
            "--no-write",
        ],
    );
    assert_eq!(no_debug_fix.code, 0);
    assert!(no_debug_fix.stderr.is_empty(), "{}", no_debug_fix.stderr);

    // 4. Empty directory and symlink traversal under --paths with --debug logging.
    let empty_dir = dir.join("empty");
    std::fs::create_dir(&empty_dir).unwrap();
    let empty_run = leankeel_with_adapter(
        &dir,
        &warn_adapter,
        &["--debug", "source", "check-source", "--paths", "empty"],
    );
    assert_eq!(empty_run.code, 0);
    assert_eq!(empty_run.json()["Files"], serde_json::json!([]));
    assert!(
        empty_run.stderr.contains("no .lean files found"),
        "{}",
        empty_run.stderr
    );

    let scan_dir = dir.join("scan");
    std::fs::create_dir(&scan_dir).unwrap();
    std::os::unix::fs::symlink(&sample_file, scan_dir.join("Symlink.lean")).unwrap();
    let symlink_run = leankeel_with_adapter(
        &dir,
        &warn_adapter,
        &["--debug", "source", "check-source", "--paths", "scan"],
    );
    assert_eq!(symlink_run.code, 0);
    assert_eq!(symlink_run.json()["Files"], serde_json::json!([]));
    assert!(
        symlink_run.stderr.contains("skipping symlink"),
        "{}",
        symlink_run.stderr
    );

    // 5. Negative integers and floats in [lean-options] fail with exit code 254.
    for bad_opt in ["maxHeartbeats = -1\n", "maxHeartbeats = 1.5\n"] {
        let cfg = dir.join("bad-opt.toml");
        std::fs::write(&cfg, format!("[lean-options]\n{bad_opt}")).unwrap();
        let run = leankeel_with_adapter(
            &dir,
            &warn_adapter,
            &[
                "source",
                "check-source",
                "--config",
                "bad-opt.toml",
                "--source",
                "def a : Nat := 1\n",
            ],
        );
        assert_eq!(run.code, 254, "for {bad_opt}: {}", run.stderr);
        assert!(
            run.stderr.contains("lean-options.maxHeartbeats"),
            "{}",
            run.stderr
        );
    }

    std::fs::remove_dir_all(dir).unwrap();
}

/// Runs leankeel with extra variables; `None` removes one.
fn leankeel_env(dir: &Path, vars: &[(&str, Option<&str>)], args: &[&str]) -> Run {
    let mut command = leankeel_command();
    command.args(args).current_dir(dir).stdin(Stdio::null());
    for (name, value) in vars {
        match value {
            Some(value) => command.env(name, value),
            None => command.env_remove(name),
        };
    }
    let output = command.output().unwrap();
    Run {
        code: output.status.code().unwrap(),
        stdout: String::from_utf8(output.stdout).unwrap(),
        stderr: String::from_utf8(output.stderr).unwrap(),
    }
}

fn real_adapter() -> PathBuf {
    std::fs::canonicalize(std::env::var_os("LEANKEEL_ADAPTER").unwrap()).unwrap()
}

/// An adapter that logs each start to `starts` and then runs the real one.
fn counting_adapter(dir: &Path) -> PathBuf {
    write_fake_adapter(
        dir,
        "counting.sh",
        &format!(
            "[ \"$1\" = --lean-version ] || echo start >> '{}'\nexec '{}' \"$@\"",
            dir.join("starts").display(),
            real_adapter().display()
        ),
    )
}

fn take_starts(dir: &Path) -> usize {
    let starts = std::fs::read_to_string(dir.join("starts")).unwrap_or_default();
    let _ = std::fs::remove_file(dir.join("starts"));
    starts.lines().count()
}

fn message_json(kind: &str, text: &str, fixes: &str) -> String {
    format!(
        r#"{{"Kind":"{kind}","Severity":"warning","Start":{{"Line":1,"Column":0}},"End":{{"Line":1,"Column":1}},"Message":"{text}","Text":"{text}","Fixes":[{fixes}]}}"#
    )
}

const FIRST_BYTE_FIX: &str =
    r#"{"Title":"first","NewText":"z","Start":{"Line":1,"Column":0},"End":{"Line":1,"Column":1}}"#;

#[test]
fn fix_source_over_paths_needs_write_or_check() {
    let dir = workspace("paths-mode");
    std::fs::write(dir.join("A.lean"), UNUSED_VARIABLE).unwrap();
    for extra in [
        &[][..],
        &["--write", "--no-write"],
        &["--check", "--no-check"],
    ] {
        let mut args = vec!["source", "fix-source", "--paths", "A.lean"];
        args.extend(extra);
        let run = leankeel_in(&dir, &args, "");
        assert_eq!(run.code, 252, "{}\n{}", run.stdout, run.stderr);
        assert_eq!(run.json()["Kind"], "usage");
        assert!(run.stderr.contains("--write or --check"), "{}", run.stderr);
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn single_input_fixes_print_what_remains_and_a_summary() {
    let dir = workspace("fix-output");
    let source = format!("{UNUSED_VARIABLE}theorem open' : 1 = 2 := sorry\n");
    let file = dir.join("A.lean");
    std::fs::write(&file, &source).unwrap();
    let fix = |output: &str, extra: &[&str]| {
        let mut args = vec![
            "--output",
            output,
            "source",
            "fix-source",
            "--file",
            "A.lean",
        ];
        args.extend(extra);
        leankeel_in(&dir, &args, "")
    };

    let table = fix("table", &[]);
    assert_eq!(
        table.stdout,
        "Level\tRule\tLine\tColumn\tFixes\tMessage\nwarn\thasSorry\t4\t8\t0\tdeclaration uses `sorry`\n\nDeny\tWarn\tApplied\tRejected\tPath\n0\t1\t2\t0\tA.lean\n"
    );
    let dry = fix("text", &[]);
    assert!(dry.stdout.starts_with("def first (x _y"), "{}", dry.stdout);
    assert!(dry.stderr.contains("[hasSorry]"), "{}", dry.stderr);

    let written = fix("text", &["--write"]);
    assert_eq!(written.code, 0);
    assert_eq!(
        written.stdout,
        "A.lean:4:8: warn [hasSorry] declaration uses `sorry`\n"
    );
    assert!(written.stderr.is_empty(), "{}", written.stderr);
    assert!(
        std::fs::read_to_string(&file)
            .unwrap()
            .starts_with("def first (x _y")
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn parallel_jobs_keep_the_order_of_the_input() {
    let dir = workspace("jobs");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/project"),
        &dir,
    );
    let check = |jobs: &str| {
        let args = [
            "source",
            "check-source",
            "--jobs",
            jobs,
            "--paths",
            "Keel.lean",
            "Missing.lean",
            "Keel",
        ];
        leankeel_in(&dir, &args, "")
    };
    let serial = check("1");
    let parallel = check("3");
    assert_eq!(serial.code, 254);
    assert_eq!(parallel.code, 254);
    assert_eq!(serial.json(), parallel.json());
    assert_eq!(serial.json()["Summary"]["Warn"], 3);
    assert_eq!(check("0").code, 252);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn one_adapter_process_serves_a_fix_unless_isolated() {
    let dir = workspace("resident");
    let adapter = counting_adapter(&dir);
    let source = format!("{UNUSED_VARIABLE}\n{UNUSED_SIMP_ARG}");
    let fix = |extra: &[&str]| {
        let mut args = vec!["source", "fix-source", "--source", &source];
        args.extend(extra);
        let run = leankeel_with_adapter(&dir, &adapter, &args);
        assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
        (run.json(), take_starts(&dir))
    };
    let (resident, starts) = fix(&[]);
    assert_eq!(starts, 1);
    let (isolated, isolated_starts) = fix(&["--isolate"]);
    assert!(isolated_starts > 1, "{isolated_starts}");
    assert_eq!(resident, isolated);
    assert_eq!(resident["Summary"]["Applied"], 4);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn the_adapter_reuses_imports_only_for_the_same_header() {
    let request = |source: &str| {
        serde_json::json!({
            "ProtocolVersion": 1, "FileName": "A.lean", "Source": source,
            "Options": {}, "Setup": null, "HygieneRules": [], "CollectAxioms": true,
        })
    };
    let mut child = Command::new(real_adapter())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    for source in [
        "import Lean\naxiom a : 1 = 2\n",
        "import Lean\ntheorem b : 1 = 1 := by decide\n",
        "import Init\n",
    ] {
        writeln!(stdin, "{}", request(source)).unwrap();
    }
    drop(stdin);
    let output = child.wait_with_output().unwrap();
    let replies: Vec<Value> = String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .filter(|line| !line.is_empty())
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(replies.len(), 3);
    assert_eq!(replies[0]["Axioms"], serde_json::json!(["a"]));
    assert_eq!(replies[1]["Axioms"], serde_json::json!([]));
    assert_eq!(replies[2]["Restart"], true);
}

#[test]
fn a_toolchain_mismatch_is_reported_or_resolved_with_a_cached_build() {
    let dir = workspace("toolchain");
    std::fs::write(dir.join("lakefile.toml"), "name = \"keel\"\n").unwrap();
    std::fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v9.9.9\n").unwrap();
    std::fs::write(dir.join("A.lean"), "def a : Nat := 1\n").unwrap();
    let args = ["source", "check-source", "--file", "A.lean"];
    let cache = dir.join("cache");
    let cache_var = ("LEANKEEL_CACHE_DIR", Some(cache.to_str().unwrap()));

    let run = leankeel_env(&dir, &[cache_var], &args);
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    assert!(run.stderr.contains("uses Lean 9.9.9"), "{}", run.stderr);
    assert!(run.stderr.contains("elan"), "{}", run.stderr);
    assert!(!cache.exists());

    // Stand-ins for the tools that elan selects for the project's toolchain.
    let bin = dir.join("bin");
    std::fs::create_dir(&bin).unwrap();
    write_fake_adapter(&bin, "lean", "echo 'Lean (version 9.9.9, Release)'");
    let reply = format!(
        r#"{{"ProtocolVersion":1,"HygieneRules":[],"Messages":[{}]}}"#,
        message_json("test.built", "built", "")
    );
    let reply_file = dir.join("reply.json");
    std::fs::write(&reply_file, reply).unwrap();
    write_fake_adapter(
        &bin,
        "lake",
        &format!(
            "case \"$1\" in\nbuild)\n  test -f Main.lean && test \"$(cat lean-toolchain)\" = leanprover/lean4:v9.9.9 || exit 1\n  echo build >> '{}'\n  mkdir -p .lake/build/bin\n  printf '%s\\n' '#!/bin/sh' 'read -r _request' 'cat \"{}\"' > .lake/build/bin/leankeel-adapter\n  chmod +x .lake/build/bin/leankeel-adapter ;;\nenv) shift; exec \"$@\" ;;\nsetup-file) echo '{{}}' ;;\nesac",
            dir.join("starts").display(),
            reply_file.display()
        ),
    );
    let path = format!("{}:{}", bin.display(), std::env::var("PATH").unwrap());
    for _ in 0..2 {
        let run = leankeel_env(&dir, &[cache_var, ("PATH", Some(&path))], &args);
        assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
        assert_eq!(rules(&run.json()), ["test.built"]);
    }
    assert_eq!(take_starts(&dir), 1);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_fix_that_adds_an_axiom_is_rejected() {
    let dir = workspace("axiom-guard");
    let adapter = write_fake_adapter(
        &dir,
        "axioms.sh",
        &format!(
            "while IFS= read -r req; do\n  case \"$req\" in\n  *'\"Source\":\"ab\"'*) echo '{{\"ProtocolVersion\":1,\"Axioms\":[\"propext\"],\"Messages\":[{}]}}' ;;\n  *) echo '{{\"ProtocolVersion\":1,\"Axioms\":[\"propext\",\"sorryAx\"],\"Messages\":[]}}' ;;\n  esac\ndone",
            message_json("linter.unusedVariables", "unused", FIRST_BYTE_FIX)
        ),
    );
    let run = leankeel_with_adapter(&dir, &adapter, &["source", "fix-source", "--source", "ab"]);
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    assert_eq!(report["Source"], "ab");
    assert_eq!(report["Rejected"][0]["Reason"], "new-axiom");
    assert_eq!(report["Summary"]["Fixable"], 1);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn undetermined_axiom_dependencies_are_a_diagnostic() {
    let dir = workspace("undetermined");
    std::fs::write(
        dir.join("leankeel.toml"),
        "[rules]\n\"leankeel.nonStandardAxiom\" = \"deny\"\n",
    )
    .unwrap();
    let source = "import Lean\nopen Lean\nset_option debug.skipKernelTC true in\nrun_meta addDecl (.thmDecl { name := `ghost, levelParams := [], type := mkConst ``True, value := mkConst `missing })\ntheorem known : 1 = 1 := rfl\n";
    let run = leankeel_in(&dir, &["source", "check-source", "--source", source], "");
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    let report = run.json();
    assert_eq!(rules(&report), ["leankeel.nonStandardAxiom"]);
    let message = report["Diagnostics"][0]["Message"].as_str().unwrap();
    assert!(
        message.contains("'ghost' could not be determined"),
        "{message}"
    );
    assert!(message.contains("missing"), "{message}");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn project_discovery_stops_at_a_repository_and_can_be_disabled() {
    let dir = workspace("boundary");
    std::fs::write(dir.join("lakefile.toml"), "not a lakefile").unwrap();
    let inner = dir.join("repo/src");
    std::fs::create_dir_all(&inner).unwrap();
    std::fs::write(inner.join("A.lean"), "def a : Nat := 1\n").unwrap();
    let check = |extra: &[&str]| {
        let mut args = vec!["source", "check-source", "--file", "A.lean"];
        args.extend(extra);
        leankeel_in(&inner, &args, "")
    };
    assert_eq!(check(&[]).code, 254);
    assert_eq!(check(&["--no-project"]).code, 0);
    assert_eq!(check(&["--no-project", "--project-dir", "."]).code, 252);
    // A worktree has a `.git` file instead of a directory.
    std::fs::write(dir.join("repo/.git"), "gitdir: elsewhere\n").unwrap();
    let run = check(&[]);
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn the_adapter_is_found_on_path() {
    let dir = workspace("path-adapter");
    let bin = dir.join("bin");
    std::fs::create_dir(&bin).unwrap();
    std::os::unix::fs::symlink(real_adapter(), bin.join("leankeel-adapter")).unwrap();
    let path = format!("{}:{}", bin.display(), std::env::var("PATH").unwrap());
    let run = leankeel_env(
        &dir,
        &[("LEANKEEL_ADAPTER", None), ("PATH", Some(&path))],
        &["source", "check-source", "--source", UNUSED_SIMP_ARG],
    );
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(run.json()["Summary"]["Warn"], 2);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn literal_source_uses_the_options_and_imports_of_the_project() {
    let dir = workspace("source-setup");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/project"),
        &dir,
    );
    let source = "import Keel.Basic\n\ndef undocumented : Nat := 1\n";
    let args = ["source", "check-source", "--source", source];
    let run = leankeel_in(&dir, &args, "");
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(rules(&run.json()), ["linter.missingDocs"]);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn unknown_own_rules_are_errors_and_settings_without_effect_warn_once() {
    let dir = workspace("rule-names");
    for name in ["A.lean", "B.lean"] {
        std::fs::write(dir.join(name), "def a : Nat := 1\n").unwrap();
    }
    let config = dir.join("leankeel.toml");
    for text in [
        "[rules]\n\"leankeel.customAxioms\" = \"deny\"\n",
        "[fix]\nrules = [\"lean.trythis\"]\n",
    ] {
        std::fs::write(&config, text).unwrap();
        let run = leankeel_in(&dir, &["source", "check-source", "--file", "A.lean"], "");
        assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
        assert!(run.stderr.contains("unknown rule"), "{}", run.stderr);
        assert_eq!(run.json()["Kind"], "input");
    }
    std::fs::write(
        &config,
        "[rules]\n\"lean.error\" = \"allow\"\n\"linter.unknownElsewhere\" = \"deny\"\n\n[axioms]\nallow = []\n",
    )
    .unwrap();
    let fix = |rule: &str| {
        let args = [
            "source",
            "fix-source",
            "--check",
            "--paths",
            "A.lean",
            "B.lean",
            "--rules",
            rule,
        ];
        leankeel_in(&dir, &args, "")
    };
    assert_eq!(fix("leankeel.nope").code, 254);
    let run = fix("hasSorry");
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    for part in ["lean.error", "hasSorry", "[axioms] allow"] {
        assert_eq!(run.stderr.matches(part).count(), 1, "{}", run.stderr);
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn failures_are_json_with_a_kind() {
    let run = leankeel(&["source", "check-source", "--file", "/nonexistent/A.lean"]);
    assert_eq!(run.code, 254);
    assert_eq!(run.json()["Kind"], "input");
    assert!(run.json()["Error"].as_str().unwrap().contains("A.lean"));

    let run = leankeel(&["source", "check-source", "--paths", "/nonexistent/A.lean"]);
    assert_eq!(run.json()["Files"][0]["Kind"], "input");

    let run = leankeel_with_adapter(
        Path::new("."),
        Path::new("/nonexistent/leankeel-adapter"),
        &["source", "check-source", "--source", ""],
    );
    assert_eq!(run.code, 255);
    assert_eq!(run.json()["Kind"], "internal");

    let run = leankeel(&["source", "check-source", "--unknown"]);
    assert_eq!(run.code, 252);
    assert_eq!(run.json()["Kind"], "usage");
    for args in [
        &["--output", "text", "source", "check-source"][..],
        &["--output=table", "source", "check-source", "--file", "/no"],
    ] {
        let run = leankeel(args);
        assert_ne!(run.code, 0);
        assert!(run.stdout.is_empty(), "{}", run.stdout);
        assert!(!run.stderr.is_empty());
    }
}

#[test]
fn allowed_diagnostics_are_shown_on_request() {
    let source = "#check Nat\n";
    assert_eq!(check(source)["Diagnostics"], serde_json::json!([]));
    let args = [
        "source",
        "check-source",
        "--show-allowed",
        "--source",
        source,
    ];
    let run = leankeel(&args);
    assert_eq!(run.code, 0);
    let report = run.json();
    assert_eq!(rules(&report), ["lean.info"]);
    assert_eq!(report["Diagnostics"][0]["Level"], "allow");
    assert_eq!(report["Summary"]["Warn"], 0);
    // `Fixable` counts only the diagnostics whose rule is selected for fixing.
    assert_eq!(check(SIMP_QUESTION)["Summary"]["Fixable"], 0);
    assert_eq!(check(UNUSED_VARIABLE)["Summary"]["Fixable"], 2);
}

#[test]
fn a_timeout_fails_the_input_and_rejects_a_candidate() {
    let dir = workspace("timeout");
    let adapter = write_fake_adapter(
        &dir,
        "slow.sh",
        &format!(
            "while IFS= read -r req; do\n  case \"$req\" in\n  *'\"Source\":\"ab\"'*) echo '{{\"ProtocolVersion\":1,\"Axioms\":[],\"Messages\":[{}]}}' ;;\n  *) sleep 60 ;;\n  esac\ndone",
            message_json("linter.unusedVariables", "unused", FIRST_BYTE_FIX)
        ),
    );
    let start = std::time::Instant::now();
    let run = leankeel_with_adapter(
        &dir,
        &adapter,
        &[
            "source",
            "check-source",
            "--timeout",
            "1",
            "--source",
            "slow",
        ],
    );
    assert_eq!(run.code, 254, "{}\n{}", run.stdout, run.stderr);
    assert!(run.stderr.contains("timed out after 1 seconds"));

    std::fs::write(dir.join("leankeel.toml"), "timeout = 1\n").unwrap();
    let run = leankeel_with_adapter(&dir, &adapter, &["source", "fix-source", "--source", "ab"]);
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(run.json()["Rejected"][0]["Reason"], "timeout");
    assert!(start.elapsed() < std::time::Duration::from_secs(30));

    std::fs::write(dir.join("leankeel.toml"), "timeout = 0\n").unwrap();
    let run = leankeel_with_adapter(
        &dir,
        &adapter,
        &["source", "check-source", "--source", "ab"],
    );
    assert_eq!(run.code, 254);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_round_limit_keeps_the_verified_fixes_and_warns() {
    let args = |rounds: &'static str| {
        [
            "source",
            "fix-source",
            "--max-rounds",
            rounds,
            "--source",
            UNUSED_SIMP_ARG,
        ]
    };
    let run = leankeel(&args("1"));
    assert_eq!(run.code, 0, "{}\n{}", run.stdout, run.stderr);
    assert_eq!(run.json()["Summary"]["Applied"], 1);
    assert!(run.stderr.contains("--max-rounds"), "{}", run.stderr);
    let run = leankeel(&args("9"));
    assert_eq!(run.json()["Summary"]["Applied"], 2);
    assert!(run.stderr.is_empty(), "{}", run.stderr);
    assert_eq!(leankeel(&args("0")).code, 252);
}
