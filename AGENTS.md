# Leankeel

Rust edition 2024, clap derive, serde, toml, leanfran, flake-parts and treefmt-nix. Run
`nix develop --command make check` and `nix build` before committing.

Leankeel reports Lean's diagnostics as rules using the message kinds that Lean attaches. It
applies the fixes Lean suggests. Its opt-in `leankeel.*` proof-hygiene rules inspect the elaborated
environment for custom axioms, axiom dependencies, unsafe declarations, and the `extern` and
`implemented_by` attributes. Each defaults to `allow` and has no fix.

## Lean and Rust

`native/Main.lean` is the adapter, a native Lean 4.35.0 program. It reads one JSON request
(`ProtocolVersion`, `FileName`, `Source`, `Options`, `Setup`, `HygieneRules`) from standard input,
runs the frontend with `Elab.async` enabled while isolating elaborator standard output, and prints
one JSON object with `ProtocolVersion`, evaluated `HygieneRules`, and every message: kind,
severity, range, full text, text without hints, and the suggestions embedded in the message as hint
widgets. Code action titles come from the `TryThisInfo` nodes of the info trees. A failure of the
analysis itself is returned as `{"ProtocolVersion": 1, "Error": ...}`. Proof-hygiene analysis uses
local constants from the final environment, including private user declarations, and skips
compiler-generated details. The adapter returns `AxiomDependencies` for the enabled
`leankeel.nonStandardAxiom` rule. Rust applies the generated policy with `[axioms] allow`, which
replaces the default list of `propext`, `Classical.choice`, and `Quot.sound`. Rust recomputes
UTF-8 byte offsets from `(Line, Column)` in `LineIndex::resolve` because Lean normalizes CRLF to LF
inside `FileMap`.

Deterministic decisions that do not depend on I/O are Lean definitions with theorems, embedded with
`leanfran::lean!` and generated into Rust. Long list traversals (`chosenFrom`, `piecesFrom`,
`shiftFrom`) use tail recursion so generated Rust executes in constant stack space:

- `src/plan.rs` (29 theorems): `pieces` and `chosen` select non-overlapping edits and describe the
  new text; `shift` moves the span of a rejected fix across applied edits.
- `src/verdict.rs` (4 theorems): `accept` keeps a change only when diagnostics shrink without a new
  one.
- `src/policy.rs` (11 theorems): `level`, `fixable`, `exitCode` and `disallowedAxioms`.

The 44 theorems across the three blocks are categorized into three classes:
1. **Independent property** (33 theorems): invariants, conservation laws, ordering, multi-edit
   accumulation, span-width preservation, and cross-definition equivalences.
2. **Definitional equivalence** (11 theorems): boolean-to-proposition rewrites (`↔`), recurrence
   unfoldings, and branch characterizations that double-check definitions and rule tables.
3. **Concrete check** (0 theorems): variable-free ground evaluations (`rfl` / `decide` on a single
   input).

| Module | Theorem | Category | Property |
| --- | --- | --- | --- |
| `src/plan.rs` | `fits_iff` | Definitional equivalence | An edit fits iff its endpoints are ordered, at or after the cursor, and within the source. |
| `src/plan.rs` | `disjointOrderedFrom_iff` | Definitional equivalence | Non-overlapping span ordering unfolds to cursor ordering, valid width, and ordered tail. |
| `src/plan.rs` | `chosenFrom_acc` | Independent property | The tail-recursive `chosenFrom` accumulator prepends `acc.reverse` to the empty-accumulator run. |
| `src/plan.rs` | `piecesFrom_acc` | Independent property | The tail-recursive `piecesFrom` accumulator prepends `acc.reverse` to the empty-accumulator run. |
| `src/plan.rs` | `chosenFrom_cons` | Definitional equivalence | `chosenFrom` with an empty accumulator unfolds to the structural head-step recurrence. |
| `src/plan.rs` | `piecesFrom_cons` | Definitional equivalence | `piecesFrom` with an empty accumulator unfolds to the structural head-step recurrence. |
| `src/plan.rs` | `pieces_nil` | Definitional equivalence | With zero edits, the whole source is kept for every length. |
| `src/plan.rs` | `piecesFrom_valid` | Independent property | Every kept slice has ordered endpoints within the source. |
| `src/plan.rs` | `kept_plus_removed` | Independent property | Kept and removed lengths add up to the unprocessed source length. |
| `src/plan.rs` | `inserted_eq_chosen` | Independent property | The planner's inserted indices match its selected edits at every cursor and index. |
| `src/plan.rs` | `increasing_of_le` | Independent property | An ordered piece sequence remains ordered from an earlier cursor. |
| `src/plan.rs` | `piecesFrom_increasing` | Independent property | Kept slices follow source order without overlap. |
| `src/plan.rs` | `strictlyIncreasingFrom_of_le` | Independent property | Strictly increasing index bounds weaken monotonically to smaller lower bounds. |
| `src/plan.rs` | `chosenFrom_strictlyIncreasing` | Independent property | Selected edit indices increase strictly from the starting index. |
| `src/plan.rs` | `isSortedNat_of_strictlyIncreasingFrom` | Independent property | Any list satisfying `strictlyIncreasingFrom` passes the executable `isSortedNat` check. |
| `src/plan.rs` | `chosenFrom_sorted` | Independent property | `chosenFrom` always emits strictly sorted indices. |
| `src/plan.rs` | `chosen_sorted` | Independent property | `chosen` always returns edit indices in strictly ascending order. |
| `src/plan.rs` | `chosenSpansFrom_disjointOrdered` | Independent property | Spans selected from any cursor are pairwise non-overlapping and ordered. |
| `src/plan.rs` | `chosenSpans_disjointOrdered` | Independent property | Spans selected from the start of a file are pairwise non-overlapping and ordered. |
| `src/plan.rs` | `shift_nil` | Independent property | An empty edit list preserves a rejected fix's span. |
| `src/plan.rs` | `shift_before` | Independent property | An edit after a rejected fix preserves its span. |
| `src/plan.rs` | `shift_after` | Independent property | An edit before a rejected fix shifts both endpoints by its length change. |
| `src/plan.rs` | `shift_touched` | Independent property | An overlapping edit invalidates the rejected fix in the shift traversal. |
| `src/plan.rs` | `beforeSpan_stop_le` | Independent property | Every edit retained by `beforeSpan` ends at or before the target span's start. |
| `src/plan.rs` | `shiftFrom_append_before` | Independent property | Shifting across any prefix of preceding edits accumulates `totalInserted` and `totalRemoved`. |
| `src/plan.rs` | `shift_beforeSpan` | Independent property | Shifting across arbitrarily many preceding edits translates both endpoints by net length delta. |
| `src/plan.rs` | `shiftFrom_width` | Independent property | `shiftFrom` across ordered non-overlapping edits preserves the span's width. |
| `src/plan.rs` | `shift_preserves_width` | Independent property | `shift` across any ordered non-overlapping edit sequence preserves `width` whenever `some`. |
| `src/plan.rs` | `pieces_chosen` | Independent property | The inserted indices in the emitted text match the applied edits reported by Rust. |
| `src/verdict.rs` | `accept_shrinks` | Independent property | An accepted change strictly reduces the number of diagnostics. |
| `src/verdict.rs` | `accept_no_new` | Independent property | An accepted change preserves or reduces the count of every diagnostic key. |
| `src/verdict.rs` | `accept_irreflexive` | Independent property | An unchanged diagnostic list is rejected. |
| `src/verdict.rs` | `accept_removing_head` | Independent property | Removing the first diagnostic while retaining the rest is accepted. |
| `src/policy.rs` | `disallowedAxioms_eq_filter` | Definitional equivalence | Axiom filtering equals membership filtering outside the allow list. |
| `src/policy.rs` | `mem_disallowedAxioms` | Definitional equivalence | An axiom appears in the result iff it is used and outside the allow list. |
| `src/policy.rs` | `error_is_deny` | Independent property | Lean errors always have deny level regardless of configuration. |
| `src/policy.rs` | `first_setting_wins` | Independent property | The first matching configuration entry determines the override. |
| `src/policy.rs` | `configured_warning` | Definitional equivalence | A configured warning has the configured level. |
| `src/policy.rs` | `allowed_is_not_fixed` | Independent property | Allow-level diagnostics are excluded from fixes. |
| `src/policy.rs` | `exit_zero_iff` | Definitional equivalence | Exit status is zero iff there is no deny-level diagnostic. |
| `src/policy.rs` | `exit_is_zero_or_254` | Independent property | Diagnostic exit status is always either zero or 254. |
| `src/policy.rs` | `level_defaults` | Definitional equivalence | Unconfigured warnings default to warn and information to allow. |
| `src/policy.rs` | `level_override` | Independent property | The first matching setting applies to both non-error severities. |
| `src/policy.rs` | `fixable_iff` | Definitional equivalence | A diagnostic is fixable iff selected and at warn or deny level. |

`audit/` is a separate Lake package using
[leanassay](https://github.com/conao3/lean-leanassay) at the revision pinned in its
manifest. All eight generated functions called by Rust have an `#assay` command in
`audit/Audit/`, grouped by source block. Add an independent-property
theorem and an audit command with each generated function used by Rust.
`make audit` (`lake -d audit build --wfail`) runs on the developer's machine and in CI when
Lean model or audit files change. It rejects missing theorems, functions whose mutants
are all unrefuted, holes, and hypotheses without a satisfying sampled input.
The audit mutates the named function's body; helper properties are listed above
with their own scope. Equivalent results mean equal outputs on sampled inputs.

| Audited function | Mutants | Refuted | Holes | Untested | Equivalent | Ill-typed or failed at runtime |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `pieces` | 4 | 4 | 0 | 0 | 0 | 0 |
| `chosen` | 4 | 4 | 0 | 0 | 0 | 0 |
| `shift` | 4 | 4 | 0 | 0 | 0 | 0 |
| `accept` | 7 | 7 | 0 | 0 | 0 | 0 |
| `level` | 9 | 9 | 0 | 0 | 0 | 0 |
| `fixable` | 6 | 6 | 0 | 0 | 0 | 0 |
| `exitCode` | 6 | 6 | 0 | 0 | 0 | 0 |
| `disallowedAxioms` | 8 | 8 | 0 | 0 | 0 | 0 |
| Total | 48 | 48 | 0 | 0 | 0 | 0 |

The audit covers all eight Rust entry points. Exclusions and timeouts are both zero.

Rust owns the command line, configuration, file and process I/O, `lake setup-file` and
`lake env`. `src/lib.rs` calls the generated functions on the real path; do not reimplement
their logic in Rust.

Commit `lean/` and `.leanfran/cache/` together with the source of a `lean!` block. `make check`
fails when they differ from what the build generates.

## CLI and verification conventions

- **Command grammar**: `<cli> [global options] <command> <subcommand> [--parameter value ...]`,
  with `--kebab-case` named parameters only (no positional arguments), boolean flag pairs
  (`--debug` / `--no-debug`, `--write` / `--no-write`, `--check` / `--no-check`), `file://PATH`
  and `file:///dev/stdin` support on `--source` (reading inherited stdin without reopening
  `/dev/stdin`), global `--output json|text|table` (default `json`) and `--version`, and `help` at
  every command level.
- **JSON keys and exit codes**: All JSON output keys use PascalCase. Exit status is `0` on success,
  `252` on CLI syntax or parameter conflicts, `254` on denied diagnostics, input/elaboration errors,
  concurrent file modification during `--write`, or `--check` detecting a verified change, and
  `255` on internal or adapter protocol failures.
- **Verified fix loop**: A fix is applied only through the verification loop of `fix` in
  `src/lib.rs`, and `--write` atomically replaces the target file only if its on-disk content still
  matches the analyzed original.
- **Rule and proof hygiene tests**: Every rule listed in `RULES` has a test that fails on an
  offending input and passes on a clean one, and a fixed file is checked again. `make check`
  verifies the generated proofs under `lean/` with `lean/leankeel.toml` (`hasSorry` and all five
  `leankeel.*` proof-hygiene rules set to `deny`).
- **Adapter binary**: `LEANKEEL_ADAPTER` names the adapter executable. The Makefile points it at
  `native/.lake/build/bin/leankeel-adapter`; the Nix package wraps the binary with it.

## Verification

- `git config core.hooksPath .githooks`: enables the pre-commit hook running `make check`.
- `nix develop --command make check`: adapter build, `nix fmt -- --ci`, Clippy,
  `lake -d lean build --wfail` for the theorems, a proof-hygiene self-check of the generated Lean
  proofs under `lean/` using `lean/leankeel.toml`, the generated-code check, unit tests and the CLI
  tests in `tests/cli.rs` (which run the adapter, including the Lake projects under
  `tests/fixtures/`: package options and imports in `project`, a linter defined by the project and
  module-system files in `extension`).
- `nix develop --command make audit`: the mutation audit of the theorems.
- `nix build`: the package with the adapter; its check phase runs the same tests.
- `result/bin/leankeel source check-source --file <file>` exercises the installed binary.

## Release

Maintainers can publish a patch release from `master` with the following command.
Use `minor` or `major` for a larger version bump.

```sh
gh workflow run release.yml --repo conao3/rust-leankeel --ref master -f version_bump=patch
```
