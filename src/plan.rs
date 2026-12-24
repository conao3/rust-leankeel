leanfran::lean! {
    pub mod model;
    r#"
    structure Span where
      start : Nat
      stop : Nat
      deriving DecidableEq, Repr

    inductive Piece where
      | keep (start stop : Nat)
      | insert (index : Nat)
      deriving DecidableEq, Repr

    def width (span : Span) : Nat := span.stop - span.start

    def shiftFrom (span : Span) (added removed : Nat) : List (Span × Nat) → Option Span
      | [] => some ⟨span.start + added - removed, span.stop + added - removed⟩
      | (edit, inserted) :: rest =>
        if edit.stop ≤ span.start then
          shiftFrom span (added + inserted) (removed + width edit) rest
        else if span.stop ≤ edit.start then
          some ⟨span.start + added - removed, span.stop + added - removed⟩
        else none

    def shift (span : Span) (applied : List (Span × Nat)) : Option Span :=
      shiftFrom span 0 0 applied

    def touches (previous : Option Span) (edit : Span) : Bool :=
      match previous with
      | none => false
      | some last => edit.start == last.stop && (width last == 0 || width edit == 0)

    def fits (len pos : Nat) (previous : Option Span) (edit : Span) : Bool :=
      pos ≤ edit.start && edit.start ≤ edit.stop && edit.stop ≤ len && !touches previous edit

    def chosenFrom (len pos index : Nat) (previous : Option Span) (acc : List Nat) : List Span → List Nat
      | [] => acc.reverse
      | edit :: rest =>
        if fits len pos previous edit then
          chosenFrom len edit.stop (index + 1) (some edit) (index :: acc) rest
        else chosenFrom len pos (index + 1) previous acc rest

    def piecesFrom (len pos index : Nat) (previous : Option Span) (acc : List Piece) :
        List Span → List Piece
      | [] => (.keep pos len :: acc).reverse
      | edit :: rest =>
        if fits len pos previous edit then
          piecesFrom len edit.stop (index + 1) (some edit)
            (.insert index :: .keep pos edit.start :: acc) rest
        else piecesFrom len pos (index + 1) previous acc rest

    def chosen (len : Nat) (edits : List Span) : List Nat := chosenFrom len 0 0 none [] edits

    def pieces (len : Nat) (edits : List Span) : List Piece := piecesFrom len 0 0 none [] edits

    def Piece.valid (len : Nat) : Piece → Prop
      | .keep start stop => start ≤ stop ∧ stop ≤ len
      | .insert _ => True

    def keptLength : List Piece → Nat
      | [] => 0
      | .keep start stop :: rest => (stop - start) + keptLength rest
      | .insert _ :: rest => keptLength rest

    def removedFrom (len pos : Nat) (previous : Option Span) : List Span → Nat
      | [] => 0
      | edit :: rest =>
        if fits len pos previous edit then width edit + removedFrom len edit.stop (some edit) rest
        else removedFrom len pos previous rest

    def inserted : List Piece → List Nat
      | [] => []
      | .keep _ _ :: rest => inserted rest
      | .insert index :: rest => index :: inserted rest

    def increasing (pos : Nat) : List Piece → Prop
      | [] => True
      | .keep start stop :: rest => pos ≤ start ∧ start ≤ stop ∧ increasing stop rest
      | .insert _ :: rest => increasing pos rest

    def strictlyIncreasingFrom (bound : Nat) : List Nat → Prop
      | [] => True
      | x :: xs => bound ≤ x ∧ strictlyIncreasingFrom (x + 1) xs

    def isSortedNat : List Nat → Bool
      | [] => true
      | [_] => true
      | a :: b :: rest => a < b && isSortedNat (b :: rest)

    def chosenSpansFrom (len pos : Nat) (previous : Option Span) : List Span → List Span
      | [] => []
      | edit :: rest =>
        if fits len pos previous edit then edit :: chosenSpansFrom len edit.stop (some edit) rest
        else chosenSpansFrom len pos previous rest

    def chosenSpans (len : Nat) (edits : List Span) : List Span :=
      chosenSpansFrom len 0 none edits

    def separatedFrom (previous : Option Span) : List Span → Bool
      | [] => true
      | edit :: rest => !touches previous edit && separatedFrom (some edit) rest

    def disjointOrderedFrom (pos : Nat) : List Span → Bool
      | [] => true
      | edit :: rest =>
        pos ≤ edit.start && edit.start ≤ edit.stop && disjointOrderedFrom edit.stop rest

    def totalInserted : List (Span × Nat) → Nat
      | [] => 0
      | (_, ins) :: rest => ins + totalInserted rest

    def totalRemoved : List (Span × Nat) → Nat
      | [] => 0
      | (edit, _) :: rest => width edit + totalRemoved rest

    def beforeSpan (span : Span) : List (Span × Nat) → List (Span × Nat)
      | [] => []
      | (edit, ins) :: rest =>
        if edit.stop ≤ span.start then (edit, ins) :: beforeSpan span rest
        else beforeSpan span rest

    theorem touches_iff (last edit : Span) :
        touches (some last) edit = true ↔
          edit.start = last.stop ∧ (width last = 0 ∨ width edit = 0) := by
      simp [touches]

    theorem fits_iff (len pos : Nat) (previous : Option Span) (edit : Span) :
        fits len pos previous edit = true ↔
          pos ≤ edit.start ∧ edit.start ≤ edit.stop ∧ edit.stop ≤ len ∧
            touches previous edit = false := by
      simp [fits, and_assoc]

    theorem disjointOrderedFrom_iff (pos : Nat) (edit : Span) (rest : List Span) :
        disjointOrderedFrom pos (edit :: rest) = true ↔
          pos ≤ edit.start ∧ edit.start ≤ edit.stop ∧ disjointOrderedFrom edit.stop rest = true := by
      simp [disjointOrderedFrom, and_assoc]

    theorem chosenFrom_acc (len : Nat) (edits : List Span) :
        ∀ pos index previous acc,
          chosenFrom len pos index previous acc edits =
            acc.reverse ++ chosenFrom len pos index previous [] edits := by
      induction edits with
      | nil => intro pos index previous acc; simp [chosenFrom]
      | cons edit rest ih =>
        intro pos index previous acc
        unfold chosenFrom
        split
        next =>
          rw [ih edit.stop (index + 1) (some edit) (index :: acc),
            ih edit.stop (index + 1) (some edit) [index]]
          simp [List.reverse_cons, List.append_assoc]
        next => exact ih pos (index + 1) previous acc

    theorem piecesFrom_acc (len : Nat) (edits : List Span) :
        ∀ pos index previous acc,
          piecesFrom len pos index previous acc edits =
            acc.reverse ++ piecesFrom len pos index previous [] edits := by
      induction edits with
      | nil => intro pos index previous acc; simp [piecesFrom]
      | cons edit rest ih =>
        intro pos index previous acc
        unfold piecesFrom
        split
        next =>
          rw [ih edit.stop (index + 1) (some edit) (.insert index :: .keep pos edit.start :: acc)]
          rw [ih edit.stop (index + 1) (some edit) [.insert index, .keep pos edit.start]]
          simp [List.reverse_cons, List.append_assoc]
        next => exact ih pos (index + 1) previous acc

    theorem chosenFrom_cons (len pos index : Nat) (previous : Option Span) (edit : Span)
        (rest : List Span) :
        chosenFrom len pos index previous [] (edit :: rest) =
          if fits len pos previous edit then
            index :: chosenFrom len edit.stop (index + 1) (some edit) [] rest
          else chosenFrom len pos (index + 1) previous [] rest := by
      conv => lhs; unfold chosenFrom
      split
      next => rw [chosenFrom_acc]; simp
      next => rfl

    theorem piecesFrom_cons (len pos index : Nat) (previous : Option Span) (edit : Span)
        (rest : List Span) :
        piecesFrom len pos index previous [] (edit :: rest) =
          if fits len pos previous edit then
            .keep pos edit.start :: .insert index ::
              piecesFrom len edit.stop (index + 1) (some edit) [] rest
          else piecesFrom len pos (index + 1) previous [] rest := by
      conv => lhs; unfold piecesFrom
      split
      next => rw [piecesFrom_acc]; simp
      next => rfl

    theorem pieces_nil (len : Nat) : pieces len [] = [.keep 0 len] := rfl

    theorem piecesFrom_valid (len : Nat) (edits : List Span) :
        ∀ pos index previous, pos ≤ len →
          ∀ piece ∈ piecesFrom len pos index previous [] edits, piece.valid len := by
      induction edits with
      | nil =>
        intro pos index previous h piece hp
        simp [piecesFrom] at hp
        subst hp
        exact ⟨h, Nat.le_refl len⟩
      | cons edit rest ih =>
        intro pos index previous h piece hp
        rw [piecesFrom_cons] at hp
        split at hp
        next hfit =>
          have ⟨h1, _, h3, _⟩ := (fits_iff len pos previous edit).mp hfit
          simp only [List.mem_cons] at hp
          rcases hp with hp | hp | hp
          next => subst hp; exact ⟨h1, by omega⟩
          next => subst hp; trivial
          next => exact ih edit.stop (index + 1) (some edit) h3 piece hp
        next => exact ih pos (index + 1) previous h piece hp

    theorem kept_plus_removed (len : Nat) (edits : List Span) :
        ∀ pos index previous, pos ≤ len →
          keptLength (piecesFrom len pos index previous [] edits) +
            removedFrom len pos previous edits = len - pos := by
      induction edits with
      | nil => intro pos index previous _; simp [piecesFrom, keptLength, removedFrom]
      | cons edit rest ih =>
        intro pos index previous h
        rw [piecesFrom_cons]
        unfold removedFrom
        split
        next hfit =>
          have ⟨h1, h2, h3, _⟩ := (fits_iff len pos previous edit).mp hfit
          have := ih edit.stop (index + 1) (some edit) h3
          simp only [keptLength, width]
          omega
        next => exact ih pos (index + 1) previous h

    theorem inserted_eq_chosen (len : Nat) (edits : List Span) :
        ∀ pos index previous,
          inserted (piecesFrom len pos index previous [] edits) =
            chosenFrom len pos index previous [] edits := by
      induction edits with
      | nil => intro pos index previous; rfl
      | cons edit rest ih =>
        intro pos index previous
        rw [piecesFrom_cons, chosenFrom_cons]
        split
        next => simp [inserted, ih]
        next => exact ih pos (index + 1) previous

    theorem increasing_of_le (pieces : List Piece) :
        ∀ low high, low ≤ high → increasing high pieces → increasing low pieces := by
      induction pieces with
      | nil => intro _ _ _ _; trivial
      | cons piece rest ih =>
        intro low high hle h
        cases piece with
        | keep start stop => exact ⟨Nat.le_trans hle h.1, h.2.1, h.2.2⟩
        | insert _ => exact ih low high hle h

    theorem piecesFrom_increasing (len : Nat) (edits : List Span) :
        ∀ pos index previous, pos ≤ len →
          increasing pos (piecesFrom len pos index previous [] edits) := by
      induction edits with
      | nil => intro pos index previous h; exact ⟨Nat.le_refl pos, h, trivial⟩
      | cons edit rest ih =>
        intro pos index previous h
        rw [piecesFrom_cons]
        split
        next hfit =>
          have ⟨h1, h2, h3, _⟩ := (fits_iff len pos previous edit).mp hfit
          exact ⟨Nat.le_refl pos, h1,
            increasing_of_le _ edit.start edit.stop h2 (ih edit.stop (index + 1) (some edit) h3)⟩
        next => exact ih pos (index + 1) previous h

    theorem strictlyIncreasingFrom_of_le (xs : List Nat) :
        ∀ low high, low ≤ high → strictlyIncreasingFrom high xs → strictlyIncreasingFrom low xs := by
      cases xs with
      | nil => intro _ _ _ _; trivial
      | cons _ _ => intro low high hle h; exact ⟨Nat.le_trans hle h.1, h.2⟩

    theorem chosenFrom_strictlyIncreasing (len : Nat) (edits : List Span) :
        ∀ pos index previous,
          strictlyIncreasingFrom index (chosenFrom len pos index previous [] edits) := by
      induction edits with
      | nil => intro _ _ _; trivial
      | cons edit rest ih =>
        intro pos index previous
        rw [chosenFrom_cons]
        split
        next => exact ⟨Nat.le_refl index, ih edit.stop (index + 1) (some edit)⟩
        next =>
          exact strictlyIncreasingFrom_of_le _ index (index + 1) (Nat.le_succ index)
            (ih pos (index + 1) previous)

    theorem isSortedNat_of_strictlyIncreasingFrom (xs : List Nat) :
        ∀ bound, strictlyIncreasingFrom bound xs → isSortedNat xs = true := by
      induction xs with
      | nil => intro _ _; rfl
      | cons a rest ih =>
        cases rest with
        | nil => intro _ _; rfl
        | cons b _ =>
          intro _ h
          have hab : a < b := Nat.lt_of_succ_le h.2.1
          simp [isSortedNat, hab, ih (a + 1) h.2]

    theorem chosenFrom_sorted (len pos index : Nat) (previous : Option Span)
        (edits : List Span) :
        isSortedNat (chosenFrom len pos index previous [] edits) = true :=
      isSortedNat_of_strictlyIncreasingFrom (chosenFrom len pos index previous [] edits) index
        (chosenFrom_strictlyIncreasing len edits pos index previous)

    theorem chosen_sorted (len : Nat) (edits : List Span) :
        isSortedNat (chosen len edits) = true :=
      chosenFrom_sorted len 0 0 none edits

    theorem chosenSpansFrom_disjointOrdered (len : Nat) (edits : List Span) :
        ∀ pos previous,
          disjointOrderedFrom pos (chosenSpansFrom len pos previous edits) = true := by
      induction edits with
      | nil => intro _ _; rfl
      | cons edit rest ih =>
        intro pos previous
        unfold chosenSpansFrom
        split
        next hfit =>
          have ⟨h1, h2, _, _⟩ := (fits_iff len pos previous edit).mp hfit
          exact (disjointOrderedFrom_iff pos edit
            (chosenSpansFrom len edit.stop (some edit) rest)).mpr
            ⟨h1, h2, ih edit.stop (some edit)⟩
        next => exact ih pos previous

    theorem chosenSpansFrom_separated (len : Nat) (edits : List Span) :
        ∀ pos previous, separatedFrom previous (chosenSpansFrom len pos previous edits) = true := by
      induction edits with
      | nil => intro _ _; rfl
      | cons edit rest ih =>
        intro pos previous
        unfold chosenSpansFrom
        split
        next hfit =>
          have ⟨_, _, _, h4⟩ := (fits_iff len pos previous edit).mp hfit
          simp [separatedFrom, h4, ih edit.stop (some edit)]
        next => exact ih pos previous

    theorem chosenSpans_separated (len : Nat) (edits : List Span) :
        separatedFrom none (chosenSpans len edits) = true :=
      chosenSpansFrom_separated len edits 0 none

    theorem chosenSpans_disjointOrdered (len : Nat) (edits : List Span) :
        disjointOrderedFrom 0 (chosenSpans len edits) = true :=
      chosenSpansFrom_disjointOrdered len edits 0 none

    theorem shift_nil (span : Span) : shift span [] = some span := rfl

    theorem shift_before (span edit : Span) (inserted : Nat)
        (h1 : span.stop ≤ edit.start) (h2 : span.start < edit.stop) :
        shift span [(edit, inserted)] = some span := by
      have h3 : ¬ edit.stop ≤ span.start := by omega
      simp [shift, shiftFrom, h1, h3]

    theorem shift_after (span edit : Span) (inserted : Nat) (h : edit.stop ≤ span.start) :
        shift span [(edit, inserted)] =
          some ⟨span.start + inserted - width edit, span.stop + inserted - width edit⟩ := by
      simp [shift, shiftFrom, h]

    theorem shift_touched (span edit : Span) (inserted added removed : Nat)
        (rest : List (Span × Nat)) (h1 : span.start < edit.stop) (h2 : edit.start < span.stop) :
        shiftFrom span added removed ((edit, inserted) :: rest) = none := by
      have h3 : ¬ edit.stop ≤ span.start := by omega
      have h4 : ¬ span.stop ≤ edit.start := by omega
      simp [shiftFrom, h3, h4]

    theorem beforeSpan_stop_le (span : Span) (edits : List (Span × Nat)) :
        ∀ pair ∈ beforeSpan span edits, pair.1.stop ≤ span.start := by
      induction edits with
      | nil => intro _ hp; contradiction
      | cons hd tl ih =>
        rcases hd with ⟨edit, ins⟩
        intro pair hp
        unfold beforeSpan at hp
        split at hp
        next h =>
          simp only [List.mem_cons] at hp
          rcases hp with hp | hp
          · subst hp; exact h
          · exact ih pair hp
        next => exact ih pair hp

    theorem shiftFrom_append_before (span : Span) (before : List (Span × Nat)) :
        ∀ after added removed,
          (∀ pair ∈ before, pair.1.stop ≤ span.start) →
          shiftFrom span added removed (before ++ after) =
            shiftFrom span (added + totalInserted before) (removed + totalRemoved before) after := by
      induction before with
      | nil =>
        intro after added removed _
        simp [totalInserted, totalRemoved]
      | cons pair rest ih =>
        rcases pair with ⟨edit, ins⟩
        intro after added removed hbefore
        have hedit : edit.stop ≤ span.start := hbefore (edit, ins) List.mem_cons_self
        have hrest : ∀ p ∈ rest, p.1.stop ≤ span.start := fun p hp =>
          hbefore p (List.mem_cons_of_mem _ hp)
        simp only [List.cons_append, shiftFrom, hedit, ↓reduceIte, totalInserted, totalRemoved]
        rw [ih after (added + ins) (removed + width edit) hrest]
        ac_rfl

    theorem shift_beforeSpan (span : Span) (edits : List (Span × Nat)) :
        shift span (beforeSpan span edits) =
          some ⟨span.start + totalInserted (beforeSpan span edits) - totalRemoved (beforeSpan span edits),
                span.stop + totalInserted (beforeSpan span edits) - totalRemoved (beforeSpan span edits)⟩ := by
      have h := shiftFrom_append_before span (beforeSpan span edits) [] 0 0
        (beforeSpan_stop_le span edits)
      simp only [List.append_nil, Nat.zero_add] at h
      simp [shift, h, shiftFrom]

    theorem shiftFrom_width (span : Span) (applied : List (Span × Nat)) :
        ∀ added removed pos moved,
          pos ≤ span.start →
          span.start ≤ span.stop →
          removed ≤ pos →
          disjointOrderedFrom pos (applied.map Prod.fst) = true →
          shiftFrom span added removed applied = some moved →
          width moved = width span := by
      induction applied with
      | nil =>
        intro added removed pos moved hpos hspan hrem _ hshift
        simp [shiftFrom] at hshift
        subst hshift
        simp only [width]
        omega
      | cons pair rest ih =>
        rcases pair with ⟨edit, ins⟩
        intro added removed pos moved hpos hspan hrem hdisj hshift
        simp only [List.map_cons] at hdisj
        have ⟨h1, h2, h3⟩ := (disjointOrderedFrom_iff pos edit (rest.map Prod.fst)).mp hdisj
        unfold shiftFrom at hshift
        split at hshift
        next hbefore =>
          have hrem' : removed + width edit ≤ edit.stop := by
            simp only [width]
            omega
          exact ih (added + ins) (removed + width edit) edit.stop moved hbefore hspan hrem' h3 hshift
        next =>
          split at hshift
          next =>
            simp at hshift
            subst hshift
            simp only [width]
            omega
          next => contradiction

    theorem shift_preserves_width (span : Span) (applied : List (Span × Nat))
        (hspan : span.start ≤ span.stop)
        (hdisj : disjointOrderedFrom 0 (applied.map Prod.fst) = true) :
        match shift span applied with
        | none => True
        | some moved => width moved = width span := by
      cases h : shift span applied with
      | none => trivial
      | some moved =>
        exact shiftFrom_width span applied 0 0 0 moved (Nat.zero_le _) hspan (Nat.le_refl 0) hdisj h

    theorem pieces_chosen (len : Nat) (edits : List Span) :
        inserted (pieces len edits) = chosen len edits :=
      inserted_eq_chosen len edits 0 0 none
    "#
}
