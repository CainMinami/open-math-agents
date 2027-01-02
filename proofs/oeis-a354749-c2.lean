import OMAStatements.S_oeis_a354749_c2
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

open OMA.S_oeis_a354749_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a354749_c2.main := by
  have sum_ge (a : Nat) (L : List Nat) (ha : a ∈ L) : a ≤ L.sum := by
    induction L with
    | nil => simp at ha
    | cons b L ih =>
      simp only [List.mem_cons] at ha
      rw [List.sum_cons]
      rcases ha with h | h
      · omega
      · have := ih h
        omega
  constructor
  · intro x P hx
    have hx1 : 1 ≤ x := hx
    have hm : P.sum + 1 ≤ x * (P.sum + 1) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (P.sum + 1) hx1
    have hb : bound x P * x ≥ bound x P := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (bound x P) hx1
    have hb' : P.sum < bound x P := by
      unfold bound
      omega
    refine ⟨?_, ?_, ?_⟩
    · unfold bound
      omega
    · unfold bound
      rw [Nat.coprime_add_mul_left_left]
      simp
    · intro hp
      have := sum_ge _ _ hp
      omega
  · have hterms : [1,2,3,4,5,6].map term = [1,2,3,4,5,2] := by decide
    refine ⟨hterms, ?_⟩
    intro h
    have hrepeat : term 2 = term 6 := by decide
    have := h 2 6 (by decide) (by decide) hrepeat
    omega
