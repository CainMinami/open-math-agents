import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3
import Mathlib

open Finset Nat
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3.H1 := by
  intro n hn h4 R U hUR
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨-, hp⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0] at hp
  have hd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hp, ← prod_const]
    refine (prod_dvd_prod_of_dvd _ _ fun p h => ?_).trans
      (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _))
    obtain ⟨h2, h⟩ := mem_erase.1 h
    exact (odd_one.add_odd ((prime_of_mem_primeFactors h).odd_of_ne_two h2).pow).two_dvd
  rw [padicValNat_dvd_iff_le (by omega), padicValNat.mul two_ne_zero hn0,
    padicValNat.self one_lt_two, ← factorization_def n prime_two, ← filter_ne',
    ← card_filter_add_card_filter_not (fun p => n.factorization p = 1), filter_filter,
    filter_filter] at hd
  simp only [← ne_eq] at hd
  have : (R \ U).card + U.card = R.card := card_sdiff_add_card_eq_card hUR
  dsimp only [R] at this ⊢
  refine ⟨by omega, by omega, fun q hq => ?_⟩
  obtain ⟨h, h2, h3⟩ := mem_filter.1 (mem_sdiff.1 hq).1
  have hq := prime_of_mem_primeFactors h
  have := hq.factorization_pos_of_dvd hn0 (dvd_of_mem_primeFactors h)
  have := hq.two_le
  exact ⟨hq, by omega, by omega⟩
