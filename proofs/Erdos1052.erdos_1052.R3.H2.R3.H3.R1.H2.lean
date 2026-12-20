import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R3.H3.R1.H2

Take `.factorization 2` of `∏ (1 + p ^ e_p) = 2 * n` and evaluate `v_2(1 + p ^ e_p) = 1` on `A`.

Credit: @DPS0340
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1.H2 := by
  intro n hn hP ha
  have par : ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
      (1 + p ^ e).factorization 2 = 1 := by
    intro p e hp hp2 h
    have := hp.eq_two_or_odd.resolve_left hp2
    have w (k) := Nat.prime_two.pow_dvd_iff_le_factorization (k := k) (by positivity : 1 + p ^ e ≠ 0)
    have h1 := w 1
    have h2 := w 2
    have : p ^ e % 4 = 1 := by
      rcases h with ⟨k, rfl⟩ | h
      · have : p ^ 2 % 4 = 1 := by
          rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h <;> simp [Nat.pow_mod, h]
        simp [← two_mul, pow_mul, Nat.pow_mod, this]
      · simp [Nat.pow_mod, h]
    omega
  have hv := congrArg (fun m => m.factorization 2) hP
  simp only [Nat.factorization_prod fun p _ => (by omega : 1 + p ^ n.factorization p ≠ 0),
    Nat.factorization_mul two_ne_zero hn.ne', Finsupp.coe_add, Pi.add_apply,
    Finsupp.coe_finsetSum, Finset.sum_apply, Nat.prime_two.factorization_self] at hv
  rw [add_comm, ← hv, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases h2 : p = 2
  · simp [h2, Nat.factorization_eq_zero_of_not_dvd (add_comm 1 (2 ^ n.factorization 2) ▸
      (Nat.even_pow.2 ⟨even_two, (by omega : n.factorization 2 ≠ 0)⟩).add_one.not_two_dvd_nat)]
  · by_cases hA : Even (n.factorization p) ∨ p % 4 = 1
    · simp [h2, hA, par p _ (Nat.prime_of_mem_primeFactors hp) h2 hA]
    · simp [h2, hA]
