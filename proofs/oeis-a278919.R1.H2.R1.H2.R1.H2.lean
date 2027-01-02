import OMAReductions.R_oeis_a278919_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a278919_R1_H2_R1_H2_R1.H2 := by
  intro m _
  let S := m.primeFactors
  have h : 2^(S.erase 2).card ∣ ∏ p ∈ S.erase 2, (p-1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨hne,hp'⟩ := Finset.mem_erase.mp hp
    have := (Nat.prime_of_mem_primeFactors hp').eq_two_or_odd
    omega
  have hcard : S.card ≤ (S.erase 2).card + 1 := by
    rw [Finset.card_erase_eq_ite]
    split <;> omega
  have hv : (∏ p ∈ S.erase 2, (p-1)) ∣ m.totient := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    apply dvd_mul_of_dvd_right
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p-1) (Finset.erase_subset _ _)
  apply dvd_trans (pow_dvd_pow 2 hcard)
  rw [pow_succ']
  exact Nat.mul_dvd_mul_left 2 (dvd_trans h hv)
