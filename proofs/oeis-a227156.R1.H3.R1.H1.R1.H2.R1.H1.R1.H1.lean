import OMAReductions.R_oeis_a227156_R1_H3_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a227156

private theorem omitLarge (H : Finset ℤ) (p : ℕ) (hp : H.card < p) :
    ∃ r : ℤ, ∀ z ∈ H, ¬ (p : ℤ) ∣ z - r := by
  by_contra! hex
  have hs : Finset.Ico (0 : ℤ) (p : ℤ) ⊆ H.image (fun z => z % (p : ℤ)) := by
    intro r hr
    obtain ⟨z,hz,hd⟩ := hex r
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hr
    have he : r % (p : ℤ) = z % (p : ℤ) := Int.modEq_iff_dvd.mpr hd
    exact Finset.mem_image.mpr ⟨z,hz,he.symm.trans (Int.emod_eq_of_lt hl hu)⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_image_le
  simp only [Int.card_Ico, sub_zero, Int.toNat_natCast] at hc
  exact Nat.not_le_of_gt hp hc

theorem OMA.solution : OMA.R_oeis_a227156_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro k d ⟨f,hf⟩
  obtain ⟨H,hs,hc⟩ := Finset.exists_subset_card_eq hf
  refine ⟨H,hc,?_,?_⟩
  · intro p hp
    by_cases h : p ≤ k
    · let q : {p : Fin (k+1) // p.val.Prime} := ⟨⟨p, by omega⟩, hp⟩
      exact ⟨↑(f q).val, fun z hz => (Finset.mem_filter.mp (hs hz)).2 q⟩
    · exact omitLarge H p (by omega)
  · intro x hx y hy
    have hx' := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hs hx)).1).2
    have hy' := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hs hy)).1).1
    exact sub_le_self _ hy' |>.trans hx'
