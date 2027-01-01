import OMAStatements.S_oeis_a111338_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a111338_c2

private theorem fresh (x p : Nat) (seen : List Nat) :
    next x p seen = 0 ∨ next x p seen ∉ seen := by
  unfold next
  split
  · rename_i h
    exact Or.inr h.2
  · split
    · exact Or.inr (by assumption)
    · exact Or.inl rfl

private theorem unique (x : Nat) (seen ps : List Nat) (hs : (positive seen).Nodup) :
    (positive (generate x seen ps)).Nodup := by
  induction ps generalizing x seen with
  | nil => exact hs
  | cons p ps ih =>
    rw [generate]
    apply ih
    have h := fresh x p seen
    rcases h with he | he
    · rw [he]
      simpa [positive] using hs
    · unfold positive at *
      rw [List.filter_cons]
      split
      · apply List.nodup_cons.mpr
        exact ⟨fun h => he (List.mem_filter.mp h).1,hs⟩
      · exact hs

theorem OMA.solution : type_of% @OMA.S_oeis_a111338_c2.main := by
  refine ⟨fun ps _ => unique 1 [1] ps ?_,by decide +kernel⟩
  simp [positive]
