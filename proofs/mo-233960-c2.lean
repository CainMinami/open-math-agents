import OMAStatements.S_mo_233960_c2
import Mathlib.Init

open OMA.S_mo_233960_c2

private theorem clipped (bounds : List (Rat × Rat)) (a b x : Rat) :
    ((clip a b bounds).1 ≤ x ∧ x ≤ (clip a b bounds).2) ↔
    (a ≤ x ∧ x ≤ b ∧ ∀ z ∈ bounds, z.1 ≤ x ∧ x ≤ z.2) := by
  induction bounds generalizing a b with
  | nil => simp [clip]
  | cons z rest ih =>
    obtain ⟨v, w⟩ := z
    rw [clip, ih]
    simp only [List.forall_mem_cons]
    by_cases hv : a ≤ v <;> by_cases hw : w ≤ b <;>
      simp only [hv, hw, if_true, if_false] <;> grind

theorem OMA.solution : type_of% @OMA.S_mo_233960_c2.main := by
  intro a b bounds
  refine ⟨clipped bounds a b, ?_⟩
  intro _ c₀ c₁ c₂ c₃
  generalize (clip a b bounds).1 = l
  generalize (clip a b bounds).2 = u
  dsimp only [polynomial, primitive12]
  have h : (2 : Rat) * ((l + u) / 2) = l + u := by
    rw [Rat.mul_comm, Rat.div_mul_cancel (by decide)]
  grind
