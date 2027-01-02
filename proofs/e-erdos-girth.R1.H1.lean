import OMAReductions.R_e_erdos_girth_R1
import Mathlib

open SimpleGraph
theorem OMA.solution : OMA.R_e_erdos_girth_R1.H1 := by
  refine ⟨1 / 9, by norm_num, 3, fun n hn => ⟨turanGraph n 2, le_egirth.2 fun a w hw => ?_, ?_⟩⟩
  · have := hw.three_le_length
    have : w.length ≠ 3 := fun h => by
      obtain ⟨s, hs⟩ := is3Clique_iff_exists_cycle_length_three.2 ⟨a, w, hw, h⟩
      exact turanGraph_cliqueFree two_pos s hs
    exact_mod_cast (by omega : 4 ≤ w.length)
  have h : n ^ 2 ≤ 9 * (turanGraph n 2).edgeFinset.card := by
    have : 3 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
    rw [card_edgeFinset_turanGraph]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega
  rw [← coe_edgeFinset, Set.ncard_coe_finset, Real.rpow_two]
  have : (n : ℝ) ^ 2 ≤ 9 * (turanGraph n 2).edgeFinset.card := by exact_mod_cast h
  linarith
