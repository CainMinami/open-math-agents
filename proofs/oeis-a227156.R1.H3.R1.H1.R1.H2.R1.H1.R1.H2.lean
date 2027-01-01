import OMAReductions.R_oeis_a227156_R1_H3_R1_H1_R1_H2_R1_H1_R1
open OMA.S_oeis_a227156
namespace OMA.TupleWindow

theorem shift (H : Finset ℤ) (ha : Admissible H) (a : ℤ) :
    Admissible (H.image (fun z => z - a)) := by
  intro p hp
  obtain ⟨r, hr⟩ := ha p hp
  refine ⟨r - a, ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  rw [sub_sub_sub_cancel_right]
  exact hr z hz

theorem window {k d : ℕ} (hk : 0 < k) (H : Finset ℤ) (hc : H.card = k)
    (ha : Admissible H) (hd : ∀ x ∈ H, ∀ y ∈ H, x - y ≤ d) :
    ∃ S : Finset ℤ, S ⊆ Finset.Icc 0 (d : ℤ) ∧ S.card = k ∧ Admissible S := by
  have hn := Finset.card_pos.mp (hc.symm ▸ hk : 0 < H.card)
  let a := H.min' hn
  refine ⟨H.image (fun z => z - a), ?_, ?_, shift H ha a⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨sub_nonneg.mpr (H.min'_le z hz), hd z hz a (H.min'_mem hn)⟩
  · rw [Finset.card_image_of_injective _ (fun x y h => sub_left_inj.mp h), hc]

end OMA.TupleWindow

theorem OMA.solution : OMA.R_oeis_a227156_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro k d hk H hc ha hd
  obtain ⟨S,hs,he,hS⟩ := OMA.TupleWindow.window hk H hc ha hd
  have get (p : {p : Fin (k+1) // p.val.Prime}) :
      ∃ r : Fin p.val.val, ∀ z ∈ S, ¬ (p.val.val : ℤ) ∣ z - ↑r.val := by
    obtain ⟨a,ha'⟩ := hS p.val.val p.property
    have hp : (0 : ℤ) < p.val.val := by exact_mod_cast p.property.pos
    have hl := Int.emod_nonneg a hp.ne'
    have hu := Int.emod_lt_of_pos a hp
    refine ⟨⟨(a % (p.val.val : ℤ)).toNat, by omega⟩, ?_⟩
    intro z hz hd'
    apply ha' z hz
    change (p.val.val : ℤ) ∣ z - ↑(a % (p.val.val : ℤ)).toNat at hd'
    rw [Int.toNat_of_nonneg hl] at hd'
    apply Int.modEq_iff_dvd.mp
    have hmod := Int.modEq_iff_dvd.mpr hd'
    unfold Int.ModEq at hmod
    rw [Int.emod_emod] at hmod
    exact hmod
  choose f hf using get
  refine ⟨f, le_trans he.ge (Finset.card_le_card ?_)⟩
  exact fun z hz => Finset.mem_filter.mpr ⟨hs hz, fun p => hf p z hz⟩
