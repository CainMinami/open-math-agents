import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R3.H2

Since `1 < 1 + 2 ^ (-a)`, the odd abundancy product is strictly less than `2`, and restricting
to simple odd primes `S ⊆ n.primeFactors.erase 2` preserves `< 2`.

Credit: @DPS0340
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3.H2 := by
  intro n _ _ h
  have h2 : (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) < 2 := by
    nlinarith [inv_pos.2 (pow_pos two_pos (n.factorization 2) : (0 : ℚ) < _),
      Finset.prod_pos (s := n.primeFactors.erase 2) fun p _ =>
        (by positivity : (0 : ℚ) < 1 + ((p : ℚ) ^ n.factorization p)⁻¹)]
  refine ⟨h2, lt_of_le_of_lt ?_ h2⟩
  rw [← Finset.filter_ne', Finset.prod_filter, Finset.prod_filter]
  refine Finset.prod_le_prod (fun p _ => by split_ifs <;> positivity) fun p _ => ?_
  split_ifs with a b b
  · simp [a.2]
  · exact absurd a.1 b
  · simp
  · rfl
