import OMAStatements.S_mo_351757_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351757_c2.main := by
  intro x b c d
  unfold OMA.S_mo_351757_c2.bandCount
  rw [Finset.card_pos]
  constructor
  · rintro ⟨n, hn⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨h1, hx⟩, hband, hd⟩ := hn
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hd
    refine ⟨S, fun p hp => ?_, hcard, ?_⟩
    · have hp' := hS hp
      exact ⟨Nat.prime_of_mem_primeFactors hp', hband p hp'⟩
    · have h2 : ∏ p ∈ S, p ∣ ∏ p ∈ n.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hS
      have h3 := dvd_trans h2 (Nat.prod_primeFactors_dvd n)
      exact le_trans (Nat.le_of_dvd (by omega) h3) hx
  · rintro ⟨S, hS, hcard, hprod⟩
    have hpr : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
    have hfac : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod hpr
    refine ⟨∏ p ∈ S, p, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Icc, hfac]
    refine ⟨⟨?_, hprod⟩, fun p hp => (hS p hp).2, hcard.ge⟩
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => (hpr p hp).ne_zero)
