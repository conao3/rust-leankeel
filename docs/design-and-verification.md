# Design and Verification

## How a fix is verified

1. leankeel elaborates the file and reads the suggestions that Lean embeds in each message, skipping out-of-bounds ranges and no-op replacements.
2. It applies the selected suggestions that don't overlap, in source order, and elaborates the result. An insertion at the boundary of another edit counts as overlapping and waits for the next round.
3. The result is kept when it has fewer diagnostics than before, every diagnostic it has was already present, and its declarations depend on no axiom that they didn't depend on before. leankeel compares diagnostics by rule, severity and message text, without the text of the suggestion. The comparison includes diagnostics whose level is `allow`.
4. When the batch fails, leankeel tries each half of it, down to single fixes. It reports a fix that fails alone under `Rejected` and doesn't try it again unless a later applied edit touches its span.
5. The steps repeat until no selected fix is left, so leankeel applies overlapping fixes, such as two unused arguments of one `simp`, one round after another.

The verification loop always terminates: every accepted round strictly reduces the total diagnostic count (`accept_shrinks`), and within a fixed diagnostic state every unaccepted round adds at least one candidate to `rejected`, monotonically exhausting the finite set of suggestions emitted for that state.

Verification covers the file being fixed. A fix that renames a binder of a declaration, such as `y` to `_y`, changes the name that other files may pass as a named argument; build the project after fixing.

## Design

Rust owns the command line, files, the Lake project and the adapter process. The adapter (`native/Main.lean`) runs Lean's frontend with the linters enabled (isolating elaborator standard output from the JSON protocol) and returns each message with its kind, range and embedded suggestions. It answers one JSON request per line and keeps the imported environment for requests with the same header. For enabled proof-hygiene rules, it also inspects the elaborated environment and returns collected axiom names for Rust to filter.

The rules that decide what happens to the source are defined in Lean, proved, and generated into Rust by [leanfran](https://github.com/conao3/lean-leanfran):

| Module | Definitions | Theorems |
| --- | --- | --- |
| `src/plan.rs` | which edits are applied, the pieces of the new text, where a rejected fix moves after other edits | selected edits neither overlap nor touch an insertion; kept pieces lie inside the text and in increasing order; kept plus removed bytes equal the text; the inserted edits are strictly sorted and match the chosen ones; shifting across multiple non-overlapping edits accumulates length deltas, preserves span width, and invalidates touched spans |
| `src/verdict.rs` | whether a change is kept, and the axioms that it adds | a kept change has fewer diagnostics and no diagnostic occurs more often than before; no axiom is new exactly when the axioms after are a subset of those before |
| `src/policy.rs` | the level of a rule, whether it is fixed, the exit status, and disallowed axioms | axiom filtering preserves order and multiplicity while retaining exactly the disallowed axioms; errors are denied; a setting wins over the default; an allowed rule is never fixed; the status is 0 exactly when nothing is denied |

## Related tools

leankeel reports messages from Lean, imported libraries, and the project's own linters during elaboration. Its opt-in proof-hygiene rules use Lean's elaborated environment. Run `#lint`, `runLinter`, Lake's environment and text linters, and `lake shake` through their own commands.

| Tool | Role |
| --- | --- |
| Lean 4.37 and Lake | The linters, `lake lint` with the built-in environment and text linters, `lake lint --record-exceptions` to silence existing warnings in place, and `lake shake --fix` for imports. |
| Batteries and Mathlib | Environment linters (`#lint`, `runLinter`), syntax linters and the text-based style linter. Mathlib's `scripts/fix_deprecations.py` and `scripts/fix_unused_simp_args.py` rewrite sources from the warning text of a build log. |
| [lean-fmt](https://github.com/jcreinhold/lean-fmt) | A formatter and linter with its own rule set, rule codes, configuration, JSON and SARIF output, and `check --fix` for its rules. |
| leankeel | Applies the edit that Lean computed for a message, with the range and replacement taken from the message itself, for every linter that attaches a suggestion, and keeps the edit only when re-elaboration confirms it. |

## Mathlib measurement

`scripts/mathlib/` measures how many of the fixes that Lean suggests across Mathlib leankeel applies. It pins Mathlib v4.35.0 (`56a005855ea17e0b0958f73ec801ae140b0a1679`), whose toolchain is Lean 4.35.0, builds the adapter with that toolchain, fetches the upstream build cache with `lake exe cache get` instead of building Mathlib, and runs `leankeel source fix-source` without `--write` on every `Mathlib/**/*.lean` file with the default fix rules and `lean.tryThis`, under the options Mathlib builds with.

```console
scripts/mathlib/setup.sh work
scripts/mathlib/measure.sh work files.jsonl
scripts/mathlib/summarize.sh files.jsonl results/mathlib/default
CONFIG=$PWD/scripts/mathlib/analyze-tactics.toml scripts/mathlib/measure.sh work analyze.jsonl
scripts/mathlib/summarize.sh analyze.jsonl results/mathlib/analyze-tactics scripts/mathlib/analyze-tactics.toml
```

Mathlib keeps its build free of warnings, so under its own options there is nothing to fix: `results/mathlib/default/` records the run with no extra option. `results/mathlib/analyze-tactics/` adds `linter.unusedVariables.analyzeTactics`, which Lean leaves off by default and which also reports variables that are unused in tactic proofs.

On v4.35.0 the first finds no diagnostic in 8,624 files; with the second, leankeel applies 2,152 of 2,198 fixes (97.91%) in 1,007 files and rejects 46 whose edit leaves a new diagnostic or as many.

`setup.sh` needs `elan`, `git` and `cargo`; `measure.sh` needs `jq` and `timeout`, reads `JOBS` for its parallelism and `CONFIG` for a leankeel configuration, and takes a shard index and count to measure every Nth file. Each `files.jsonl` has one record per file: `Path`, `Exit`, `Seconds`, then either `Error` or the `Summary` of `fix-source`, the diagnostics left after fixing by rule and level, and the `Applied` and `Rejected` fixes. `summary.json` and `summary.md` total them; the application rate is applied fixes over applied and rejected fixes. The `Mathlib` workflow measures every 128th file with both configurations on pull requests, or every Nth on a manual run, and fails when a record differs from the committed one other than in `Seconds` and the `Reason` of a rejected fix.

## Development

```console
git config core.hooksPath .githooks
nix develop --command make check
nix build
```

`git config core.hooksPath .githooks` enables the repository's pre-commit hook, which runs `nix develop --command make check`. `make check` builds the adapter, checks formatting, runs Clippy, checks the Lean theorems, checks proof hygiene on the generated Lean proofs under `lean/` with `lean/leankeel.toml`, verifies that the generated files in `.leanfran/rust/cache/` and `lean/` match the source, and runs the tests. After changing a `lean!` block, run `nix develop --command make generate` to refresh them.

The `audit/` Lake package runs [leanassay](https://github.com/conao3/lean-leanassay) on all ten generated functions called by Rust. Run `nix develop --command make audit` after changing a generated function or a theorem: it fails on theorem coverage gaps, unrefuted mutations that change the output, and vacuous hypotheses.

The `Portability` workflow runs the tests without Nix on Linux and macOS every week and on demand.

## Release

Maintainers can publish a patch release from `master` with the following command (use `minor` or `major` for a larger version bump):

```sh
gh workflow run release.yml --repo conao3/rust-leankeel --ref master -f version_bump=patch
```
