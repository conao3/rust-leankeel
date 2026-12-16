leanfran::lean! {
    pub mod model;
    r#"
    inductive Severity where
      | information | warning | error
      deriving DecidableEq, Repr

    inductive Level where
      | allow | warn | deny
      deriving DecidableEq, Repr

    def configured (rule : String) : List (String × Level) → Option Level
      | [] => none
      | (name, level) :: rest => if name == rule then some level else configured rule rest

    def level (settings : List (String × Level)) (rule : String) (severity : Severity) : Level :=
      match severity with
      | .error => .deny
      | .warning => (configured rule settings).getD .warn
      | .information => (configured rule settings).getD .allow

    def fixable (level : Level) (selected : Bool) : Bool :=
      selected && level != .allow

    def exitCode (levels : List Level) : Nat :=
      if levels.contains .deny then 254 else 0

    def disallowedAxioms (allowed : List String) (used : List String) : List String :=
      used.filter (fun name => !allowed.contains name)

    theorem disallowedAxioms_eq_filter (allowed used : List String) :
        disallowedAxioms allowed used = used.filter (fun name => decide (name ∉ allowed)) := by
      simp [disallowedAxioms]

    theorem mem_disallowedAxioms (name : String) (allowed used : List String) :
        name ∈ disallowedAxioms allowed used ↔ name ∈ used ∧ name ∉ allowed := by
      simp [disallowedAxioms_eq_filter]

    theorem error_is_deny (settings : List (String × Level)) (rule : String) :
        level settings rule .error = .deny := rfl

    theorem first_setting_wins (rule : String) (chosen : Level) (rest : List (String × Level)) :
        configured rule ((rule, chosen) :: rest) = some chosen := by
      simp [configured]

    theorem configured_warning (settings : List (String × Level)) (rule : String) (chosen : Level)
        (h : configured rule settings = some chosen) : level settings rule .warning = chosen := by
      simp [level, h]

    theorem allowed_is_not_fixed (selected : Bool) : fixable .allow selected = false := by
      simp [fixable]

    theorem exit_zero_iff (levels : List Level) : exitCode levels = 0 ↔ Level.deny ∉ levels := by
      simp [exitCode]

    theorem exit_is_zero_or_254 (levels : List Level) : exitCode levels = 0 ∨ exitCode levels = 254 := by
      unfold exitCode
      split <;> simp

    theorem level_defaults (rule : String) :
        level [] rule .warning = .warn ∧ level [] rule .information = .allow := by
      constructor <;> rfl

    theorem level_override (rule : String) (chosen : Level) (rest : List (String × Level))
        (severity : Severity) (h : severity ≠ .error) :
        level ((rule, chosen) :: rest) rule severity = chosen := by
      cases severity <;> simp_all [level, first_setting_wins]

    theorem fixable_iff (level : Level) (selected : Bool) :
        fixable level selected = true ↔ selected = true ∧ (level = .warn ∨ level = .deny) := by
      cases level <;> cases selected <;> decide
    "#
}
