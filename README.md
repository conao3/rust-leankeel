<p align="center">
  <img src="docs/assets/banner.png" alt="leankeel: lint Lean 4 source and apply the fixes Lean itself suggests" width="880">
</p>

<p align="center"><strong>A Lean 4 linter that applies the fixes Lean itself suggests and keeps only the ones re-elaboration confirms</strong></p>

<p align="center">
  <a href="https://github.com/conao3/rust-leankeel/actions/workflows/ci.yml"><img src="https://github.com/conao3/rust-leankeel/actions/workflows/ci.yml/badge.svg?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/github/license/conao3/rust-leankeel" alt="License: Apache-2.0"></a>
  <a href="Cargo.toml"><img src="https://img.shields.io/badge/Rust-edition%202024-orange" alt="Rust edition 2024"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.37.1-blue" alt="Lean v4.37.1"></a>
  <a href="https://github.com/conao3/rust-leankeel/stargazers"><img src="https://img.shields.io/github/stars/conao3/rust-leankeel?style=flat" alt="GitHub stars"></a>
</p>

<p align="center">
  <a href="#quick-start">Quick Start</a> |
  <a href="#before-and-after">Before and After</a> |
  <a href="#highlights">Highlights</a> |
  <a href="#documentation">Documentation</a> |
  <a href="#license">License</a>
</p>

# leankeel

Lean 4 and its linters already compute structured fixes inside diagnostics (`_y` for an unused variable, the replacement declaration for a deprecated name, a shorter `simp` argument list), yet outside an editor there is no safe CLI to apply them in batch without hand editing or fragile regex scripts that can break proofs.

`leankeel` runs Lean's elaborator, extracts the structured suggestions attached to diagnostics, and applies them in place while keeping only changes that re-elaboration confirms strictly reduce diagnostics with zero new diagnostics and zero new axioms.

## Quick Start

Run directly with Nix (bundles the native Lean 4.37.1 adapter and toolchain):

```sh
nix run github:conao3/rust-leankeel -- source fix-source --file Sample.lean --write
```

Or install the Rust CLI from crates.io and build the native adapter from a matching checkout:

```sh
cargo install leankeel
make -C native build
export LEANKEEL_ADAPTER="$PWD/native/.lake/build/bin/leankeel-adapter"
```

## Before and After

Running on `tests/fixtures/Sample.lean`:

```console
$ leankeel --output text source check-source --file Sample.lean
Sample.lean:1:17: warn [linter.unusedVariables] Variable name `y` is not explicitly referenced.
Sample.lean:7:39: warn [Lean.Linter.deprecatedAttr] `oldAddComm` has been deprecated: Use `Nat.add_comm` instead
Sample.lean:10:25: warn [linter.unusedSimpArgs] This simp argument is unused: Nat.add_comm

$ leankeel --output table source fix-source --paths Sample.lean --write
Deny	Warn	Applied	Rejected	Path
0	0	3	0	Sample.lean
```

```lean
-- Before (Sample.lean)
def unusedArg (x y : Nat) : Nat :=
  x + 1

@[deprecated Nat.add_comm (since := "2026-01-01")]
theorem oldAddComm (a b : Nat) : a + b = b + a := Nat.add_comm a b

example (a b : Nat) : a + b = b + a := oldAddComm a b

example (xs : List Nat) : xs ++ [] = xs := by
  simp [List.append_nil, Nat.add_comm]

-- After (Sample.lean)
def unusedArg (x _y : Nat) : Nat :=
  x + 1

@[deprecated Nat.add_comm (since := "2026-01-01")]
theorem oldAddComm (a b : Nat) : a + b = b + a := Nat.add_comm a b

example (a b : Nat) : a + b = b + a := Nat.add_comm a b

example (xs : List Nat) : xs ++ [] = xs := by
  simp [List.append_nil]
```

## Highlights

- **Verified batch fixes:** Applies non-overlapping edits, re-elaborates, bisects failing batches down to individual suggestions, and rejects any fix that introduces a diagnostic or a new axiom.
- **Built-in and custom rules:** Fixes `linter.unusedVariables`, `linter.unusedSimpArgs`, `linter.unnecessarySimpa`, `Lean.Linter.deprecatedAttr`, and opt-in `lean.tryThis` (`simp?`, `exact?`), plus opt-in proof-hygiene checks (`leankeel.customAxiom`, `leankeel.nonStandardAxiom`, `leankeel.unsafeDecl`, `leankeel.externDecl`, `leankeel.implementedBy`).
- **Measured on Mathlib v4.35.0:** Finds 0 diagnostics across 8,624 files under default options; with `linter.unusedVariables.analyzeTactics`, applies 2,152 of 2,198 fixes (97.91%) across 1,007 files and safely rejects 46.
- **Lean-verified decision core:** Edit planning (`src/plan.rs`), acceptance verdicts (`src/verdict.rs`), and rule policy (`src/policy.rs`) are proved in Lean 4, generated into Rust via [leanfran](https://github.com/conao3/lean-leanfran), and audited with [leanassay](https://github.com/conao3/lean-leanassay).
- **CI-ready CLI:** Supports JSON (default), text, and table outputs, `--check` mode (exit 254 on pending fixes), parallel `--jobs`, and automatic adapter caching for other Lean versions.

## Documentation

- [Reference](docs/reference.md): Lean version adapter caching, full `check-source` and `fix-source` CLI options, output formats, rejection reasons, exit codes, rule table, proof-hygiene rules, `leankeel.toml` configuration, and security model.
- [Design and Verification](docs/design-and-verification.md): fix verification loop, Lean 4 theorem inventory, comparison with related tools, Mathlib measurement scripts, development workflow, and releases.

## License

Apache-2.0. See [LICENSE](LICENSE).
