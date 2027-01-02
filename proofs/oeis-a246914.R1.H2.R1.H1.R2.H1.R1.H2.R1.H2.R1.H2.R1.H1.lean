import OMAReductions.R_oeis_a246914_R1_H2_R1_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a246914.R1.H2.R1.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a246914.R1.H2.R1.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @damred

theorem OMA.solution : OMA.R_oeis_a246914_R1_H2_R1_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p k _ hi _ _ _ div3 many
  let S := (2*p+1).primeFactors
  have h3 : 3 ∈ S := Nat.mem_primeFactors.mpr ⟨by decide, div3, by omega⟩
  have size : 5 ≤ S.card := many
  have upper : (∏ q ∈ S, q) ≤ 2*p+1 :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)
  rw [← Finset.mul_prod_erase S (fun q => q) h3] at upper
  have count : 4 ≤ (S.erase 3).card := by
    rw [Finset.card_erase_of_mem h3]
    omega
  have large (q : ℕ) (hq : q ∈ S.erase 3) (hne : q ≠ 5) : 7 ≤ q := by
    obtain ⟨ne3, hm⟩ := Finset.mem_erase.mp hq
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp hm
    have := pr.two_le
    rcases pr.eq_two_or_odd with h | h
    · subst q; omega
    · omega
  have lower (T : Finset ℕ) (a : ℕ) (ha : a ≤ T.card)
      (ht : ∀ q ∈ T, 7 ≤ q) : 7^a ≤ ∏ q ∈ T, q := calc
    7^a ≤ (7 : ℕ)^T.card := Nat.pow_le_pow_right (by decide) ha
    _ = ∏ _q ∈ T, (7 : ℕ) := by rw [Finset.prod_const]
    _ ≤ ∏ q ∈ T, q := Finset.prod_le_prod' ht
  by_cases h5 : 5 ∈ S.erase 3
  · rw [← Finset.mul_prod_erase _ (fun q => q) h5] at upper
    have h := lower ((S.erase 3).erase 5) 3
      (by rw [Finset.card_erase_of_mem h5]; omega) (by
        intro q hq
        obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hq
        exact large q mem ne)
    omega
  · have h := lower _ 4 count (fun q hq => large q hq (by rintro rfl; contradiction))
    omega
