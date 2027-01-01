import OMAStatements.S_mo_158154_c2
import Mathlib.Init

open OMA.S_mo_158154_c2

private theorem nonnegSquare (x : Rat) : 0 ≤ x*x := by
  rcases Rat.nonneg_total x with h | h
  · exact Rat.mul_nonneg h h
  · have hp := Rat.mul_nonneg h h
    grind

private theorem bounds (u : Int → Rat) (i : Int) :
    excess u i ≤ 2 * invariantQ u i ∧ 2 * invariantQ u i ≤ mass u i := by
  have h₁ := nonnegSquare (u i - u (i+2))
  have h₂ := nonnegSquare (u i + u (i+2))
  unfold excess invariantQ mass
  grind

theorem OMA.solution : type_of% @OMA.S_mo_158154_c2.main := by
  intro V E u h j k
  have step (i : Int) : invariantQ u (i+1) = invariantQ u i := by
    have h₁ := h i
    have h₂ := h (i+1)
    unfold invariantQ
    rw [show i+1+1 = i+2 by omega] at h₂ ⊢
    grind
  have he : invariantQ u (j+k) = invariantQ u j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show j + ((k+1 : Nat) : Int) = j + (k : Int) + 1 by omega, step, ih]
  refine ⟨he, ?_⟩
  have h₃ := (bounds u (j+k)).2
  rw [he] at h₃
  exact Rat.le_trans (bounds u j).1 h₃
