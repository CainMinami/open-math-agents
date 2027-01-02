import OMAStatements.S_mo_478508_c2

open OMA.S_mo_478508_c2

namespace Sampling

noncomputable section

abbrev T := AddCircle (1 : ℝ)

def inclusion : AddCircle (1 : ℚ) →+ T :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ))
    (AddSubgroup.zmultiples (1 : ℝ)) (Rat.castHom ℝ).toAddMonoidHom (by
      intro q h
      obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
      apply AddSubgroup.mem_zmultiples_iff.mpr
      exact ⟨z, by simp⟩)

lemma reflects_zero (q : AddCircle (1 : ℚ)) (h : inclusion q = 0) : q = 0 := by
  induction q using QuotientAddGroup.induction_on with
  | _ x =>
    change ((x : ℝ) : AddCircle (1 : ℝ)) = 0 at h
    rw [AddCircle.coe_eq_zero_iff] at h
    obtain ⟨z, hz⟩ := h
    change (x : AddCircle (1 : ℚ)) = 0
    rw [AddCircle.coe_eq_zero_iff]
    refine ⟨z, ?_⟩
    rw [zsmul_one] at hz ⊢
    exact_mod_cast hz

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma separate (L : Submodule ℤ A) (x : A) (hx : x ∉ L) :
    ∃ f : A →ₗ[ℤ] T, L ≤ LinearMap.ker f ∧ f x ≠ 0 := by
  have h : L.mkQ x ≠ 0 := fun e => hx ((Submodule.Quotient.mk_eq_zero L).mp e)
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero h
  refine ⟨(inclusion.comp c).toIntLinearMap.comp L.mkQ, ?_, fun e => hc (reflects_zero _ e)⟩
  intro y hy
  have he : L.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hy
  rw [LinearMap.mem_ker, LinearMap.comp_apply, he, map_zero]

lemma factor (d : A →ₗ[ℤ] B) (f : A →ₗ[ℤ] T) (h : d.ker ≤ f.ker) :
    ∃ b : B →ₗ[ℤ] T, f = b.comp d := by
  let g := (d.ker.liftQ f h).comp d.quotKerEquivRange.symm.toLinearMap
  obtain ⟨b, hb⟩ := (Module.Baer.of_divisible T).extension_property
    d.range.subtype d.range.injective_subtype g
  refine ⟨b, LinearMap.ext fun x => ?_⟩
  have e := DFunLike.congr_fun hb (⟨d x, x, rfl⟩ : d.range)
  change b (d x) = d.ker.liftQ f h (d.quotKerEquivRange.symm ⟨d x, x, rfl⟩) at e
  erw [LinearMap.quotKerEquivRange_symm_apply_image d x] at e
  exact e.symm

variable (G : Type) [Group G] (n : ℕ)

lemma criterion (S : Finset (Fin n → G)) :
    Determines G n S ↔ (boundary G n).ker ≤ lattice G n S := by
  constructor
  · intro h x hx
    by_contra hn
    obtain ⟨f, hf, hne⟩ := separate _ _ hn
    obtain ⟨h₁, h₂⟩ := sup_le_iff.mp hf
    have hc : IsCocycle G n f := LinearMap.range_le_ker_iff.mp h₁
    obtain ⟨b, hb⟩ := h f 0 hc (by simp [IsCocycle]) (fun t ht =>
      h₂ (Submodule.subset_span ⟨t, ht, rfl⟩))
    rw [sub_zero] at hb
    apply hne
    rw [hb, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
  · intro h f g hf hg he
    apply factor
    refine h.trans (sup_le ?_ (Submodule.span_le.mpr ?_))
    · apply LinearMap.range_le_ker_iff.mpr
      exact (LinearMap.sub_comp (boundary G (n + 1)) f g).trans (by rw [show f.comp _ = 0 from hf,
        show g.comp _ = 0 from hg, sub_zero])
    · rintro _ ⟨t, ht, rfl⟩
      exact sub_eq_zero.mpr (he t ht)

end
end Sampling

theorem OMA.solution : type_of% @OMA.S_mo_478508_c2.main := by
  classical
  intro G _ n _
  simp_rw [Sampling.criterion]
  refine ⟨Nat.sInf_mem ?_, fun _ hk => Nat.sInf_le hk⟩
  refine ⟨_, Finset.univ, rfl, ?_⟩
  unfold lattice
  rw [Finset.coe_univ, Set.image_univ]
  have hs := (Finsupp.basisSingleOne (ι := Fin n → G) (R := ℤ)).span_eq
  simp only [Finsupp.coe_basisSingleOne] at hs
  rw [hs, sup_top_eq]
  exact le_top
