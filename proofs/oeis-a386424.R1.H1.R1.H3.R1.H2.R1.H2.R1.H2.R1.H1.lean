import OMAReductions.R_oeis_a386424_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! A lower bound on the radical from the number of distinct prime factors. -/

private lemma factorBound (n : ℕ) (hn : 0 < n) (m : ℕ)
    (hm : ∀ p ∈ n.primeFactors, m ≤ p) : m ^ n.primeFactors.card ≤ n := by
  calc
    _ = ∏ _p ∈ n.primeFactors, m := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hm
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem OMA.solution : OMA.R_oeis_a386424_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro w k hl hu _ _ _ _ _ _ _ hc
  have h := factorBound w (by omega) 2 (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h12 : 12 ≤ w.primeFactors.card := by omega
  have hw : 2 ^ 12 ≤ w := (Nat.pow_le_pow_right (by decide) h12).trans h
  norm_num at hw
  omega
