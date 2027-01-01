import OMAReductions.R_mse_3683851_R1_H1_R1_H2_R1
import Mathlib

private def primes307 : List ℕ :=
  [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307]

private lemma primes307_prime : ∀ p ∈ primes307, p.Prime := by decide +kernel

private def hasClosePrime (n : ℕ) : Bool :=
  primes307.any fun p => decide (n ≤ p) && decide ((p - n) ^ 2 < n)

private lemma all_close : ∀ n ∈ List.range 301, 126 < n → hasClosePrime n = true := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_3683851_R1_H1_R1_H2_R1.H1 := by
  intro n k hn_le hn_gt hnk
  have hmem : n ∈ List.range 301 := List.mem_range.mpr (by omega)
  have hok := all_close n hmem hn_gt
  unfold hasClosePrime at hok
  rw [List.any_eq_true] at hok
  rcases hok with ⟨p, hp_mem, hp_cond⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_cond
  refine ⟨p, primes307_prime p hp_mem, hp_cond.1, ?_⟩
  have hlt : (p - n) ^ 2 < k ^ 2 := lt_of_lt_of_le hp_cond.2 hnk
  have hpn : p - n < k := by nlinarith
  omega
