# Reference

## Installation and Lean versions

Install the Rust CLI from crates.io with Cargo:

```sh
cargo install leankeel
```

The CLI also needs the native Lean adapter. From a matching checkout of this repository with Lean and Lake 4.37.1 on your `PATH`, run:

```sh
make -C native build
export LEANKEEL_ADAPTER="$PWD/native/.lake/build/bin/leankeel-adapter"
```

Without `LEANKEEL_ADAPTER`, leankeel uses the `leankeel-adapter` in the directory of the `leankeel` executable, then the first one on `PATH`. The Nix package includes the native adapter and Lean toolchain:

```console
nix run github:conao3/rust-leankeel -- source check-source --file Sample.lean
```

`nix build` produces `result/bin/leankeel` together with the Lean adapter it calls. The package brings its own `lake` and `lean`. leankeel elaborates a file inside a Lake project with that project's imports and `leanOptions`.

### Lean versions

An adapter reads only modules compiled by its own Lean version. When the `lean-toolchain` of the Lake project names another version than the adapter's, leankeel runs `lean --version` in the project. If elan selects the project's version there, leankeel builds its adapter source with that toolchain once and keeps the result under `$LEANKEEL_CACHE_DIR`, which defaults to `$XDG_CACHE_HOME/leankeel` or `~/.cache/leankeel`. Otherwise, or when the adapter doesn't build with that version, leankeel exits 254 and names both versions. The Nix package always runs its own Lean, so it accepts only projects on that version. A toolchain name without an exact version, such as `stable`, isn't compared.

## Commands

The command line follows the AWS CLI grammar: named parameters only, JSON by default.

```text
leankeel [--output json|text|table] [--debug | --no-debug] source check-source <input> [options]
leankeel [--output json|text|table] [--debug | --no-debug] source fix-source <input> [options] [--write | --no-write] [--check | --no-check] [--rules RULE...] [--max-rounds N]
leankeel [--output json|text|table] [--debug | --no-debug] rule list-rules
```

The input is one of:

- `--file PATH`: a Lean file.
- `--source TEXT`: literal source, or `file://PATH`; `file:///dev/stdin` reads standard input.
- `--paths PATH...`: files and directories. leankeel searches directories for `.lean` files and skips symbolic links and names that start with `.`. Overlapping inputs are processed once, using the first path found. A path error is reported without skipping the other inputs.

Both `source` commands take these options:

- `--project-dir DIR`: the Lake project. By default it is the nearest directory at or above the input that holds `lakefile.toml` or `lakefile.lean`. The search ends at the first directory that holds `.git` and at the boundary of the file system.
- `--no-project`: ignore Lake projects. It cannot be combined with `--project-dir`.
- `--config FILE`: the configuration. By default it is the nearest `leankeel.toml` above the input.
- `--show-allowed` / `--no-show-allowed`: include diagnostics whose level is `allow` in every output format. `Summary` doesn't count them. The `leankeel.*` rules run only when enabled.
- `--timeout SECONDS`: the limit for each Lake command, adapter build and elaboration. It overrides `timeout` in `leankeel.toml`; without either there is no limit. leankeel kills the process group of a command that exceeds the limit and exits 254, or rejects the fix that it was verifying.
- `--jobs N`: the number of files of `--paths` to process at the same time (default 1). The output keeps the order of the input. Each job runs a Lean process with the imports of its file in memory.
- `--isolate` / `--no-isolate`: elaborate every candidate in a fresh process. By default one adapter process serves all elaborations of an input and imports the modules of an unchanged header once.

For `--source`, leankeel uses the Lake project above the working directory: Lake builds the imports of the text, and the project's `leanOptions` apply.

### `check-source`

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

`Line` is 1-based and `Column` is a 0-based count of code points, as Lean prints them, in every output format including the `path:line:column` of `text`. `Offset` is a UTF-8 byte offset. `Fixable` counts the reported diagnostics that carry a suggestion and whose rule is selected for fixing by `--rules`, `fix.rules` or the default set. With `--file` the object also has `Path`; with `--paths` the result is `{"Files": [...], "Summary": {...}}` with one such object per file, or `{"Path", "Error", "Kind"}` for a file that leankeel couldn't process.

Output formats for `check-source`:

- `--output json` (default): the JSON object above for `--file` or `--source`, or `{"Files": [...], "Summary": {...}}` for `--paths`.
- `--output text`: prints one `path:line:column: level [rule] message` line per diagnostic to standard output (`<input>` is used for `--source`).
- `--output table`: for `--file` or `--source`, prints a tab-separated diagnostic table with header `Level\tRule\tLine\tColumn\tFixes\tMessage`; for `--paths`, prints a per-file summary table with header `Deny\tWarn\tApplied\tRejected\tPath`.

### `fix-source`

Applies the first fix of every diagnostic whose rule is selected, then reports what remains. The JSON adds `Changed`, `Applied`, `Rejected` and, for `--file` and `--source`, the fixed `Source`. `--write` atomically writes changed files back (refusing to overwrite if the file changed on disk during analysis). `--paths` requires `--write` or `--check`.

When a diagnostic carries several suggestions, as `exact?` can, leankeel tries the next one after rejecting the first.

Output formats for `fix-source`:

- `--output json` (default): includes `Changed`, `Applied`, `Rejected`, `Diagnostics`, and `Summary` (plus `Source` for `--file` and `--source`, or `Files` for `--paths`).
- `--output text`: with `--write` or `--paths`, prints the remaining `path:line:column: level [rule] message` diagnostics to standard output. Otherwise writes the fixed source text to standard output and the remaining diagnostics to standard error.
- `--output table`: for `--file` or `--source`, prints the remaining diagnostics under `Level\tRule\tLine\tColumn\tFixes\tMessage`, an empty line, and the summary of the input under `Deny\tWarn\tApplied\tRejected\tPath`; for `--paths`, prints one such summary row per file.

Use `--check` in CI to exit 254 when a verified fix would change any input. It prints the normal fix report without writing source files and cannot be combined with `--write`. Rejected suggestions alone do not fail the check.

`--rules` selects the rules to fix. Without it, leankeel uses `fix.rules` in `leankeel.toml`, and without that, the rules that `rule list-rules` marks `default`. leankeel doesn't fix a diagnostic whose level is `allow`.

`--max-rounds N` ends the fix loop after N rounds, keeps what verified until then and warns on standard error when fixes were left to try. Without it the loop runs until no fix is left.

Every entry of `Rejected` has a `Reason`:

| Reason | Meaning |
| --- | --- |
| `new-diagnostic` | The file gains a diagnostic. |
| `no-progress` | The file has no new diagnostic and as many as before. |
| `new-axiom` | A declaration of the file depends on an axiom that none depended on before. |
| `undetermined-axioms` | Lean cannot determine the axioms before or after the fix. |
| `timeout` | The elaboration of the fixed file exceeded the timeout. |

### Exit status

| Status | Meaning |
| --- | --- |
| 0 | No diagnostic is denied. |
| 252 | The command line is malformed. |
| 254 | A diagnostic is denied, leankeel couldn't read or elaborate an input, a command timed out, the configuration is invalid, a target file changed on disk during `--write`, or `--check` found a verified change. |
| 255 | leankeel itself failed. |

A command that fails prints its message to standard error. With `--output json` it also prints `{"Error": "...", "Kind": "..."}` to standard output, where `Kind` is `usage` (252), `input` (254) or `internal` (255).

## Rules

A rule is the kind that Lean attaches to a message, so a linter from any library is a rule without leankeel knowing it: `linter.unusedVariables`, `linter.missingDocs`, and whatever a project's own linters emit. Messages without a kind are `lean.error`, `lean.warning` and `lean.info`; an informational message that carries a suggestion (`simp?`, `exact?`) is `lean.tryThis`.

Errors are always `deny`. A warning is `warn` and an informational message is `allow` unless `leankeel.toml` says otherwise. `leankeel rule list-rules` prints the rules that have a built-in default (`--output table` adds the `Rule\tDefaultLevel\tFix\tLeanOption\tSummary` header; `--output text` prints the tab-separated rows without a header).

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

Set the following rules to `warn` or `deny` to inspect the declarations Lean adds while elaborating the file. The rules cover public and private declarations and skip internal compiler-generated declarations. Diagnostics point to the declaration name when Lean provides a range, with the start of the file as a fallback.

- `leankeel.customAxiom` reports custom axiom declarations.
- `leankeel.nonStandardAxiom` reports one diagnostic per declaration with the disallowed axioms that Lean collects from its type and value, including transitive dependencies from imports. It skips axiom declarations themselves. When Lean cannot determine the dependencies of a declaration, the rule reports that instead. Dependencies may include `sorryAx` or the internal axioms generated by `native_decide` in Lean 4.37.
- `leankeel.unsafeDecl` reports declarations that Lean marks unsafe.
- `leankeel.externDecl` reports declarations with `@[extern]`.
- `leankeel.implementedBy` reports declarations with `@[implemented_by]`.

## Configuration

```toml
# leankeel.toml
timeout = 300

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

`[rules]` maps a rule to `allow`, `warn` or `deny`. `[fix] rules` replaces the default set of fixed rules. `[lean-options]` sets Lean options for the elaboration, on top of the package's `leanOptions`. An option that Lean doesn't know is an error, and the `weak.` prefix makes it conditional as in `lake`.

`[axioms] allow` replaces the default list of `propext`, `Classical.choice`, and `Quot.sound` for `leankeel.nonStandardAxiom`. Use the full names that Lean reports in the diagnostic. An empty list disallows every axiom dependency.

`timeout` limits each Lake command and elaboration in seconds, as `--timeout` does.

A name under `leankeel.` or `lean.` that isn't in the rule table is an error, except for the `lean.*._namedError` kinds that Lean gives its named errors. leankeel accepts any other name, since a library can define it. It warns once on standard error about a setting without an effect: a level other than `deny` for `lean.error`, a rule without a fix in `--rules` or `fix.rules`, and `[axioms] allow` while `leankeel.nonStandardAxiom` isn't enabled.

## Security

leankeel runs the Lean 4 compiler frontend and Lake on the target project. Treat `check-source` and `fix-source` like `lake build`, and run them only on trusted repositories:

- When a Lake project (`lakefile.toml` or `lakefile.lean`) is discovered upward from the input, within its Git repository and file system, or passed via `--project-dir`, leankeel invokes `lake setup-file` and `lake env`. Evaluating a `lakefile.lean` or building module dependencies executes arbitrary code and updates `.lake` on disk even during `check-source`. `--no-project` turns this off.
- When the project's `lean-toolchain` differs from the adapter's version, leankeel runs the `lean` and `lake` that elan selects for the project, which can download that toolchain.
- The native adapter enables Lean initializer execution (`enableInitializersExecution`), loads module `dynlibs` and `plugins` reported by Lake, and elaborates metaprograms (`#eval`, `run_cmd`, macros, custom linters and elaborators), all of which can run arbitrary native or interpreted code with the caller's permissions.
