<p align="center">
  <img src="docs/assets/banner.png" alt="leankeel: lint Lean 4 source and apply the fixes Lean itself suggests" width="880">
</p>

<p align="center"><strong>A Lean 4 linter that applies the fixes Lean itself suggests and keeps only the ones re-elaboration confirms</strong></p>

<p align="center">
  <a href="https://github.com/conao3/rust-leankeel/actions/workflows/ci.yml"><img src="https://github.com/conao3/rust-leankeel/actions/workflows/ci.yml/badge.svg?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/github/license/conao3/rust-leankeel" alt="License: Apache-2.0"></a>
  <a href="Cargo.toml"><img src="https://img.shields.io/badge/Rust-edition%202024-orange" alt="Rust edition 2024"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.35.0-blue" alt="Lean v4.35.0"></a>
  <a href="https://github.com/conao3/rust-leankeel/stargazers"><img src="https://img.shields.io/github/stars/conao3/rust-leankeel?style=flat" alt="GitHub stars"></a>
</p>

<p align="center">
  <a href="#run">Run</a> |
  <a href="#commands">Commands</a> |
  <a href="#rules">Rules</a> |
  <a href="#configuration">Configuration</a> |
  <a href="#how-a-fix-is-verified">Verification</a> |
  <a href="#design">Design</a> |
  <a href="#related-tools">Related tools</a> |
  <a href="#mathlib-measurement">Mathlib measurement</a> |
  <a href="#development">Development</a>
</p>

# leankeel

leankeel lints Lean 4 source and applies the fixes that Lean itself suggests. Lean and its
linters tell you what to change: an unused variable comes with `_y`, a deprecated name with
its replacement, an unused simp argument with the shorter argument list. leankeel collects
those suggestions and applies them from the command line. After every change it re-elaborates
the file, and it keeps the change only when the file has fewer diagnostics and no new one.

```console
$ leankeel --output text source check-source --file Sample.lean
Sample.lean:1:17: warn [linter.unusedVariables] Variable name `y` is not explicitly referenced.
Sample.lean:7:39: warn [Lean.Linter.deprecatedAttr] `oldAddComm` has been deprecated: Use `Nat.add_comm` instead
Sample.lean:10:25: warn [linter.unusedSimpArgs] This simp argument is unused: Nat.add_comm

$ leankeel --output text source fix-source --file Sample.lean --write
def unusedArg (x _y : Nat) : Nat :=
  x + 1

@[deprecated Nat.add_comm (since := "2026-01-01")]
theorem oldAddComm (a b : Nat) : a + b = b + a := Nat.add_comm a b

example (a b : Nat) : a + b = b + a := Nat.add_comm a b

example (xs : List Nat) : xs ++ [] = xs := by
  simp [List.append_nil]
```

You can find the sample in `tests/fixtures/Sample.lean`. leankeel targets Lean 4.35.0.

The name pairs `Lean` with `keel`, a 4-letter sailing-ship term, matching the naming pattern of
its sibling Rust tools for Lean 4 ([Leansail](https://github.com/conao3/rust-leansail) and
[Leanwake](https://github.com/conao3/rust-leanwake)).

## Installation

Install the Rust CLI from crates.io with Cargo.

```sh
cargo install leankeel
```

The CLI also needs the native Lean adapter. From a matching
checkout of this repository with Lean and Lake 4.35.0 on your PATH, run

```sh
make -C native build
export LEANKEEL_ADAPTER="$PWD/native/.lake/build/bin/leankeel-adapter"
```

The Nix package includes the native adapter and Lean toolchain.

## Run

```console
nix run github:conao3/rust-leankeel -- source check-source --file Sample.lean
```

`nix build` produces `result/bin/leankeel` together with the Lean adapter it calls. The package
brings its own `lake` and `lean`. leankeel elaborates a file inside a Lake project with that
project's imports and `leanOptions`.

## Commands

The command line follows the AWS CLI grammar: named parameters only, JSON by default.

```text
leankeel [--output json|text|table] [--debug] source check-source <input>
leankeel [--output json|text|table] [--debug] source fix-source <input> [--write | --check] [--rules RULE...]
leankeel [--output json|text|table] rule list-rules
```

The input is one of:

- `--file PATH`: a Lean file.
- `--source TEXT`: literal source, or `file://PATH`; `file:///dev/stdin` reads standard input.
- `--paths PATH...`: files and directories. leankeel searches directories for `.lean` files and
  skips symbolic links and names that start with `.`. Overlapping inputs are processed once,
  using the first path found. A path error is reported without skipping the other inputs.

`--project-dir DIR` names the Lake project; by default it is the nearest directory above the
input that holds `lakefile.toml` or `lakefile.lean`. `--config FILE` names the configuration;
by default it is the nearest `leankeel.toml` above the input.

### check-source

Reports every diagnostic whose level is `warn` or `deny`.

```json
{
  "Diagnostics": [
    {
      "Rule": "linter.unusedVariables",
      "Level": "warn",
      "Severity": "warning",
      "Range": {
        "Start": { "Line": 1, "Column": 17, "Offset": 17 },
        "End": { "Line": 1, "Column": 18, "Offset": 18 }
      },
      "Message": "Variable name `y` is not explicitly referenced. ...",
      "Fixes": [
        {
          "Title": "Try this: _y",
          "Range": {
            "Start": { "Line": 1, "Column": 17, "Offset": 17 },
            "End": { "Line": 1, "Column": 18, "Offset": 18 }
          },
          "NewText": "_y"
        }
      ]
    }
  ],
  "Summary": { "Deny": 0, "Warn": 1, "Fixable": 1, "Applied": 0, "Rejected": 0 }
}
```

`Line` is 1-based and `Column` is a 0-based count of code points, as Lean prints them. `Offset`
is a UTF-8 byte offset. With `--file` the object also has `Path`; with `--paths` the result is
`{"Files": [...], "Summary": {...}}` with one such object per file, or `{"Path", "Error"}` for a
file that leankeel couldn't process.

`--output text` prints one `path:line:column: level [rule] message` line per diagnostic.

### fix-source

Applies the first fix of every diagnostic whose rule is selected, then reports what remains.
The JSON adds `Changed`, `Applied`, `Rejected` and, for `--file` and `--source`, the fixed
`Source`. `--write` writes changed files back. `--output text` prints the fixed source for
`--file` and `--source`.

Use `--check` in CI to exit 254 when a verified fix would change any input. It prints the
normal fix report without writing source files and cannot be combined with `--write`. Rejected
suggestions alone do not fail the check.

`--rules` selects the rules to fix. Without it, leankeel uses `fix.rules` in `leankeel.toml`,
and without that, the rules that `rule list-rules` marks `default`. leankeel doesn't fix a
diagnostic whose level is `allow`.

### Exit status

| Status | Meaning |
| --- | --- |
| 0 | No diagnostic is denied. |
| 252 | The command line is malformed. |
| 254 | A diagnostic is denied, leankeel couldn't read or elaborate an input, or `--check` found a verified change. |
| 255 | leankeel itself failed. |

## Rules

A rule is the kind that Lean attaches to a message, so a linter from any library is a rule
without leankeel knowing it: `linter.unusedVariables`, `linter.missingDocs`, and whatever a
project's own linters emit. Messages without a kind are `lean.error`, `lean.warning` and
`lean.info`; an informational message that carries a suggestion (`simp?`, `exact?`) is
`lean.tryThis`.

Errors are always `deny`. A warning is `warn` and an informational message is `allow` unless
`leankeel.toml` says otherwise. `leankeel rule list-rules` prints the rules that have a
built-in default.

| Rule | Lean option | Level | Fix |
| --- | --- | --- | --- |
| `linter.unusedVariables` | `linter.unusedVariables` | warn | default |
| `linter.unusedSimpArgs` | `linter.unusedSimpArgs` | warn | default |
| `linter.unnecessarySimpa` | `linter.unnecessarySimpa` | warn | default |
| `Lean.Linter.deprecatedAttr` | `linter.deprecated` | warn | default |
| `hasSorry` | | warn | none |
| `leankeel.customAxiom` | | allow | none |
| `leankeel.nonStandardAxiom` | | allow | none |
| `leankeel.unsafeDecl` | | allow | none |
| `leankeel.externDecl` | | allow | none |
| `leankeel.implementedBy` | | allow | none |
| `lean.tryThis` | | warn | opt-in |
| `lean.error` | | deny | none |
| `lean.warning` | | warn | none |
| `lean.info` | | allow | none |

To fix any other rule whose messages carry a suggestion, name it in `--rules` or `fix.rules`.

### Proof hygiene

Set the following rules to `warn` or `deny` to inspect the declarations Lean adds while
elaborating the file. The rules cover public and private declarations and skip internal
compiler-generated declarations. Diagnostics point to the declaration name when Lean
provides a range, with the start of the file as a fallback.

- `leankeel.customAxiom` reports custom axiom declarations.
- `leankeel.nonStandardAxiom` reports one diagnostic per declaration with the disallowed axioms
  that Lean collects from its type and value, including transitive dependencies from imports.
  It skips axiom declarations themselves and declarations whose collection fails. Dependencies
  may include `sorryAx` or the internal axioms generated by `native_decide` in Lean 4.35.
- `leankeel.unsafeDecl` reports declarations that Lean marks unsafe.
- `leankeel.externDecl` reports declarations with `@[extern]`.
- `leankeel.implementedBy` reports declarations with `@[implemented_by]`.

## Configuration

```toml
# leankeel.toml
[rules]
"linter.unusedVariables" = "deny"
hasSorry = "deny"
"linter.missingDocs" = "allow"
"leankeel.nonStandardAxiom" = "deny"

[axioms]
allow = ["propext", "Classical.choice", "Quot.sound"]

[fix]
rules = ["linter.unusedVariables", "linter.unusedSimpArgs", "lean.tryThis"]

[lean-options]
"linter.missingDocs" = true
```

`[rules]` maps a rule to `allow`, `warn` or `deny`. `[fix] rules` replaces the default set of
fixed rules. `[lean-options]` sets Lean options for the elaboration, on top of the package's
`leanOptions`. An option that Lean doesn't know is an error, and the `weak.` prefix makes it
conditional as in `lake`.

`[axioms] allow` replaces the default list of `propext`, `Classical.choice`, and `Quot.sound`
for `leankeel.nonStandardAxiom`. Use the full names that Lean reports in the diagnostic.
An empty list disallows every axiom dependency.

## How a fix is verified

1. leankeel elaborates the file and reads the suggestions that Lean embeds in each message.
2. It applies the selected suggestions that don't overlap, in source order, and elaborates the
   result.
3. The result is kept when it has fewer diagnostics than before and every diagnostic it has was
   already present. leankeel compares diagnostics by rule, severity and message text, without
   the text of the suggestion.
4. When the batch fails, leankeel tries each fix alone. It reports a fix that fails alone under
   `Rejected` and doesn't try it again.
5. The steps repeat until no selected fix is left, so leankeel applies overlapping fixes, such
   as two unused arguments of one `simp`, one round after another.

Verification covers the file being fixed. A fix that renames a binder of a declaration, such as
`y` to `_y`, changes the name that other files may pass as a named argument; build the project
after fixing.

## Design

Rust owns the command line, files, the Lake project and the adapter process. The adapter
(`native/Main.lean`) runs Lean's frontend with the linters enabled and returns each message
with its kind, range and embedded suggestions. For enabled proof-hygiene rules, it also
inspects the elaborated environment and returns collected axiom names for Rust to filter.

The rules that decide what happens to the source are defined in Lean, proved, and generated
into Rust by [leanfran](https://github.com/conao3/lean-leanfran):

| Module | Definitions | Theorems |
| --- | --- | --- |
| `src/plan.rs` | which edits are applied, the pieces of the new text, where a rejected fix moves after other edits | kept pieces lie inside the text and in increasing order; kept plus removed bytes equal the text; the inserted edits are exactly the chosen ones; an edit that touches a span invalidates it |
| `src/verdict.rs` | whether a change is kept | a kept change has fewer diagnostics and no diagnostic occurs more often than before |
| `src/policy.rs` | the level of a rule, whether it is fixed, the exit status, and disallowed axioms | axiom filtering preserves order and multiplicity while retaining exactly the disallowed axioms; errors are denied; a setting wins over the default; an allowed rule is never fixed; the status is 0 exactly when nothing is denied |

## Related tools

leankeel reports messages from Lean, imported libraries, and the project's own linters during
elaboration. Its opt-in proof-hygiene rules use Lean's elaborated environment. Run
`#lint`, `runLinter`, Lake's environment and text linters, and `lake shake` through their
own commands.

| Tool | Role |
| --- | --- |
| Lean 4.35 and Lake | The linters, `lake lint` with the built-in environment and text linters, `lake lint --record-exceptions` to silence existing warnings in place, and `lake shake --fix` for imports. |
| Batteries and Mathlib | Environment linters (`#lint`, `runLinter`), syntax linters and the text-based style linter. Mathlib's `scripts/fix_deprecations.py` and `scripts/fix_unused_simp_args.py` rewrite sources from the warning text of a build log. |
| [lean-fmt](https://github.com/jcreinhold/lean-fmt) | A formatter and linter with its own rule set, rule codes, configuration, JSON and SARIF output, and `check --fix` for its rules. |
| leankeel | Applies the edit that Lean computed for a message, with the range and replacement taken from the message itself, for every linter that attaches a suggestion, and keeps the edit only when re-elaboration confirms it. |

## Mathlib measurement

`scripts/mathlib/` measures how many of the fixes that Lean suggests across Mathlib leankeel
applies. It pins Mathlib v4.35.0 (`56a005855ea17e0b0958f73ec801ae140b0a1679`), whose toolchain
is leankeel's, fetches the upstream build cache with `lake exe cache get` instead of building
Mathlib, and runs `leankeel source fix-source` without `--write` on every `Mathlib/**/*.lean`
file with the default fix rules and `lean.tryThis`, under the options Mathlib builds with.

```console
scripts/mathlib/setup.sh work
scripts/mathlib/measure.sh work files.jsonl
scripts/mathlib/summarize.sh files.jsonl results/mathlib/default
CONFIG=$PWD/scripts/mathlib/analyze-tactics.toml scripts/mathlib/measure.sh work analyze.jsonl
scripts/mathlib/summarize.sh analyze.jsonl results/mathlib/analyze-tactics scripts/mathlib/analyze-tactics.toml
```

Mathlib keeps its build free of warnings, so under its own options there is nothing to fix:
`results/mathlib/default/` records the run with no extra option. `results/mathlib/analyze-tactics/`
adds `linter.unusedVariables.analyzeTactics`, which Lean leaves off by default and which also
reports variables that are unused in tactic proofs.

On v4.35.0 the first finds no diagnostic in 8624 files; with the second, leankeel applies 2152
of 2198 fixes (97.91%) in 1007 files and rejects 46 whose edit leaves a new diagnostic or as many.

`setup.sh` needs `elan`, `git` and `cargo`; `measure.sh` needs `jq`, `bc` and `timeout`, reads
`JOBS` for its parallelism and `CONFIG` for a leankeel configuration, and takes a shard index and
count to measure every Nth file. Each `files.jsonl` has one record per file: `Path`, `Exit`,
`Seconds`, then either `Error` or the `Summary` of `fix-source`, the diagnostics left after fixing
by rule and level, and the `Applied` and `Rejected` fixes. `summary.json` and `summary.md` total
them; the application rate is applied fixes over applied and rejected fixes. The `Mathlib`
workflow measures every 128th file with both configurations on pull requests, or every Nth on a
manual run, and fails when a record differs from the committed one other than in `Seconds`.

## Development

```console
nix develop --command make check
nix build
```

`make check` builds the adapter, checks formatting, runs Clippy, checks the Lean theorems,
checks proof hygiene on the generated Lean proofs under `lean/` with `lean/leankeel.toml`,
verifies that the generated files in `.leanfran/cache/` and `lean/` match the source, and runs
the tests.

The `audit/` Lake package runs [leanassay](https://github.com/conao3/lean-leanassay)
on all eight generated functions called by Rust. Run `nix develop --command make audit`
after changing a generated function or a theorem: it fails on theorem coverage
gaps, unrefuted mutations that change the output, and vacuous hypotheses.

## Release

Maintainers can publish a patch release from `master` with the following command.
Use `minor` or `major` for a larger version bump.

```sh
gh workflow run release.yml --repo conao3/rust-leankeel --ref master -f version_bump=patch
```

## License

Apache-2.0
