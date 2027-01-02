import OMAReductions.R_mo_370047_R1_H2_R2_H2_R1
import Mathlib

-- Step mo-370047.R1.H2.R2.H2.R1.H1
-- Reduction by @chaselario. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Vacuous: for squarefree x, sigma(x^2) is the product of 1 + p + p^2 over the primes
-- p dividing x, and 1 + p + p^2 is never divisible by 5, so 5 ∣ sigma(x^2) cannot hold.

open ArithmeticFunction Function

namespace OMA.SniperE1.Mo370047

theorem five_not_dvd (p : ℕ) : ¬ 5 ∣ 1 + p + p ^ 2 := by
  intro h
  rw [← ZMod.natCast_eq_zero_iff] at h
  push_cast at h
  have key : ∀ a : ZMod 5, 1 + a + a ^ 2 ≠ 0 := by decide
  exact key _ h

theorem sigma_sq_squarefree {x : ℕ} (hx : Squarefree x) :
    sigma 1 (x ^ 2) = ∏ p ∈ x.primeFactors, (1 + p + p ^ 2) := by
  have hcop : (x.primeFactors : Set ℕ).Pairwise (Nat.Coprime on fun p => p ^ 2) := by
    intro p hp q hq hne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow 2 2
  have hm := (isMultiplicative_sigma (k := 1)).map_prod (fun p => p ^ 2) x.primeFactors hcop
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hx, ← Finset.prod_pow]
  rw [hm]
  apply Finset.prod_congr rfl
  intro p hp
  rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]

theorem five_not_dvd_sigma {x : ℕ} (hx : Squarefree x) : ¬ 5 ∣ sigma 1 (x ^ 2) := by
  rw [sigma_sq_squarefree hx]
  intro h
  obtain ⟨p, -, hp⟩ := (Nat.prime_five.prime.dvd_finsetProd_iff _).mp h
  exact five_not_dvd p hp

end OMA.SniperE1.Mo370047

theorem OMA.solution : OMA.R_mo_370047_R1_H2_R2_H2_R1.H1 := by
  intro x _ _ _ _ hsq _ _ _ _ _ _ _ h5
  exact absurd h5 (OMA.SniperE1.Mo370047.five_not_dvd_sigma hsq)
