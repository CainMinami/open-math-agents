import OMAStatements.S_mo_423904_c2
import Mathlib

namespace GlueS
open OMA.S_mo_423904_c2 Set
open scoped Manifold ContDiff

variable {m : ℕ} {M : Type} [TopologicalSpace M]

/-- a transition that agrees with a smooth one on its (smaller) source is smooth -/
lemma smooth_sub {e e' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))}
    (he : Smooth e) (hs : e'.source ⊆ e.source) (h : ∀ x ∈ e'.source, e' x = e x) : Smooth e' := by
  have h1 : e.restr e'.source ∈ contDiffGroupoid ∞ (𝓡 m) := closedUnderRestriction' he e'.open_source
  refine (contDiffGroupoid ∞ (𝓡 m)).mem_of_eqOnSource h1 ⟨?_, ?_⟩
  · rw [e.restr_source' _ e'.open_source]
    exact (inter_eq_self_of_subset_right hs).symm
  · intro x hx; exact h x hx

lemma smooth_symm {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))}
    (he : Smooth e) : Smooth e.symm := (contDiffGroupoid ∞ (𝓡 m)).symm he

section
variable {U V : Set M} {AU AV : Set (Chart m M)}

lemma glue (hUV : U ∪ V = univ) (hAU : IsSmoothAtlas U AU) (hAV : IsSmoothAtlas V AV)
    (F : OpenPartialHomeomorph M M) (hs : F.source = U) (ht : F.target = U)
    (h : ∀ φ ∈ AU, ∀ ψ ∈ AV, Smooth (φ.symm.trans (F.trans ψ))) :
    IsSmoothAtlas univ (AV ∪ (fun φ => F.symm.trans φ) '' AU) := by
  refine ⟨fun _ _ => subset_univ _, ?_, ?_⟩
  · intro x _
    have hx : x ∈ U ∪ V := by rw [hUV]; trivial
    by_cases hV : x ∈ V
    · obtain ⟨φ, hφ, hxφ⟩ := hAV.2.1 x hV
      exact ⟨φ, Or.inl hφ, hxφ⟩
    · have hU : x ∈ U := hx.resolve_right hV
      have h1 : x ∈ F.target := by rw [ht]; exact hU
      have h2 : F.symm x ∈ U := by rw [← hs]; exact F.map_target h1
      obtain ⟨φ, hφ, hxφ⟩ := hAU.2.1 _ h2
      refine ⟨_, Or.inr ⟨φ, hφ, rfl⟩, ?_⟩
      simp [h1, hxφ]
  · rintro φ (hφ | ⟨φ, hφ, rfl⟩) ψ (hψ | ⟨ψ, hψ, rfl⟩)
    · exact hAV.2.2 φ hφ ψ hψ
    · refine smooth_sub (smooth_symm (h ψ hψ φ hφ)) ?_ ?_
      · intro x hx; simpa [and_assoc] using hx
      · intro x _; simp
    · refine smooth_sub (h φ hφ ψ hψ) ?_ ?_
      · intro x hx; simpa [and_assoc] using hx
      · intro x _; simp
    · refine smooth_sub (hAU.2.2 φ hφ ψ hψ) ?_ ?_
      · intro x hx
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm, mem_inter_iff, mem_preimage, OpenPartialHomeomorph.coe_trans,
          Function.comp_apply, OpenPartialHomeomorph.symm_source] at hx ⊢
        have h3 := hx.1.2
        rw [F.left_inv h3] at hx
        exact ⟨hx.1.1, hx.2.2⟩
      · intro x hx
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm, mem_inter_iff, mem_preimage, OpenPartialHomeomorph.coe_trans,
          Function.comp_apply, OpenPartialHomeomorph.symm_source] at hx ⊢
        rw [F.left_inv hx.1.2]

open Classical in
/-- extension by the identity -/
noncomputable def ext (f : M → M) (W : Set M) (x : M) : M := if x ∈ W then f x else x

lemma ext_cont {f : M → M} {C : Set M} (hU : IsOpen U) (hV : IsOpen V) (hf : ContinuousOn f (U ∩ V))
    (hC : IsClosed C) (hCV : C ⊆ U ∩ V) (hid : ∀ x ∈ (U ∩ V) \ C, f x = x) : ContinuousOn (ext f (U ∩ V)) U := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  by_cases hxV : x ∈ V
  · have h1 : ContinuousAt f x := hf.continuousAt ((hU.inter hV).mem_nhds ⟨hx, hxV⟩)
    refine h1.congr ?_
    filter_upwards [(hU.inter hV).mem_nhds ⟨hx, hxV⟩] with y hy
    simp [ext, hy.1, hy.2]
  · have h1 : x ∈ Cᶜ := fun h => hxV (hCV h).2
    refine continuousAt_id.congr ?_
    filter_upwards [hC.isOpen_compl.mem_nhds h1] with y hy
    unfold ext
    split_ifs with h2
    · exact (hid y ⟨h2, hy⟩).symm
    · rfl

/-- the extended homeomorphism of `U` -/
noncomputable def extH (f : OpenPartialHomeomorph M M) (C : Set M) (hU : IsOpen U) (hV : IsOpen V)
    (hs : f.source = U ∩ V) (ht : f.target = U ∩ V)
    (hC : IsClosed C) (hCV : C ⊆ U ∩ V) (hid : ∀ x ∈ (U ∩ V) \ C, f x = x) : OpenPartialHomeomorph M M where
  toFun := ext f (U ∩ V)
  invFun := ext f.symm (U ∩ V)
  source := U
  target := U
  map_source' := by
    intro x hx
    unfold ext; split_ifs with h
    · have := f.map_source (hs ▸ h); rw [ht] at this; exact this.1
    · exact hx
  map_target' := by
    intro x hx
    unfold ext; split_ifs with h
    · have := f.map_target (ht ▸ h); rw [hs] at this; exact this.1
    · exact hx
  left_inv' := by
    intro x hx
    unfold ext
    by_cases h : x ∈ U ∩ V
    · have h1 := f.map_source (hs ▸ h); rw [ht] at h1
      rw [if_pos h, if_pos h1, f.left_inv (hs ▸ h)]
    · rw [if_neg h, if_neg h]
  right_inv' := by
    intro x hx
    unfold ext
    by_cases h : x ∈ U ∩ V
    · have h1 := f.map_target (ht ▸ h); rw [hs] at h1
      rw [if_pos h, if_pos h1, f.right_inv (ht ▸ h)]
    · rw [if_neg h, if_neg h]
  open_source := hU
  open_target := hU
  continuousOn_toFun := ext_cont hU hV (hs ▸ f.continuousOn) hC hCV hid
  continuousOn_invFun := ext_cont hU hV (ht ▸ f.continuousOn_symm) hC hCV (by
    intro x hx
    have h1 := hid x hx
    conv_lhs => rw [← h1]
    exact f.left_inv (hs ▸ hx.1))
end

end GlueS

open GlueS Set in
theorem OMA.solution : type_of% @OMA.S_mo_423904_c2.main := by
  intro m M _ U V AU AV hU hV hUV hAU hAV
  refine ⟨fun F hs ht _ => ⟨fun h => ⟨_, glue hUV hAU hAV F hs ht h, subset_union_left,
    fun φ hφ => Or.inr ⟨φ, hφ, rfl⟩⟩, ?_⟩, ?_⟩
  · rintro ⟨A, hA, hVA, hUA⟩ φ hφ ψ hψ
    refine smooth_sub (hA.2.2 _ (hUA φ hφ) ψ (hVA hψ)) ?_ ?_
    · intro x hx; simpa [and_assoc] using hx
    · intro x _; simp
  · intro f C hs ht h hC hCV hid
    let F := extH f C hU hV hs ht hC hCV hid
    have hFs : F.source = U := rfl
    have hFt : F.target = U := rfl
    have hFV : ∀ x ∈ U ∩ V, F x = f x := fun x hx => if_pos hx
    have hFn : ∀ x, x ∉ U ∩ V → F x = x := fun x hx => if_neg hx
    have hFC : ∀ x ∈ Cᶜ, F x = x := by
      intro x hx
      by_cases h1 : x ∈ U ∩ V
      · rw [hFV x h1]; exact hid x ⟨h1, hx⟩
      · exact hFn x h1
    have hFCs : ∀ x ∈ U, x ∈ Cᶜ → F.symm x = x := by
      intro x hU hx
      conv_lhs => rw [← hFC x hx]
      exact F.left_inv hU
    have hF : ∀ φ ∈ AU, ∀ ψ ∈ AV, OMA.S_mo_423904_c2.Smooth (φ.symm.trans (F.trans ψ)) := by
      intro φ hφ ψ hψ
      have key : ∀ x, x ∈ (φ.symm.trans (F.trans ψ)).source → φ.symm x ∈ U ∩ V := by
        intro x hx
        simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hx
        by_contra hn
        have h2 := hx.2.2
        rw [hFn _ hn] at h2
        exact hn ⟨hx.2.1, hAV.1 ψ hψ h2⟩
      refine smooth_sub (h φ hφ ψ hψ) ?_ ?_
      · intro x hx
        have k := key x hx
        simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hx ⊢
        rw [hFV _ k] at hx
        exact ⟨hx.1, by rw [hs]; exact k, hx.2.2⟩
      · intro x hx
        simp [hFV _ (key x hx)]
    refine ⟨_, glue hUV hAU hAV F hFs hFt hF, subset_union_left, ?_⟩
    have hint : interior Cᶜ = Cᶜ := hC.isOpen_compl.interior_eq
    rintro φ hφ ψ (hψ | ⟨ψ, hψ, rfl⟩)
    · have key : ∀ x ∈ ((φ.restr Cᶜ).symm.trans ψ).source, x ∈ φ.target ∧ φ.symm x ∈ Cᶜ ∧ φ.symm x ∈ ψ.source := by
        intro x hx
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          OpenPartialHomeomorph.restr_target, hint, mem_inter_iff, mem_preimage] at hx
        exact ⟨hx.1.1, hx.1.2, hx.2⟩
      refine smooth_sub (hF φ hφ ψ hψ) ?_ ?_
      · intro x hx
        obtain ⟨k1, k2, k3⟩ := key x hx
        simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
        refine ⟨k1, hAU.1 φ hφ (φ.map_target k1), ?_⟩
        rw [hFC _ k2]; exact k3
      · intro x hx
        obtain ⟨k1, k2, k3⟩ := key x hx
        simp [hFC _ k2]
    · have key : ∀ x ∈ ((φ.restr Cᶜ).symm.trans (F.symm.trans ψ)).source,
          x ∈ φ.target ∧ φ.symm x ∈ Cᶜ ∧ φ.symm x ∈ U ∧ F.symm (φ.symm x) ∈ ψ.source := by
        intro x hx
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          OpenPartialHomeomorph.restr_target, hint, mem_inter_iff, mem_preimage] at hx
        exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
      refine smooth_sub (hAU.2.2 φ hφ ψ hψ) ?_ ?_
      · intro x hx
        obtain ⟨k1, k2, k3, k4⟩ := key x hx
        rw [hFCs _ k3 k2] at k4
        simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
        exact ⟨k1, k4⟩
      · intro x hx
        obtain ⟨k1, k2, k3, k4⟩ := key x hx
        simp [hFCs _ k3 k2]
