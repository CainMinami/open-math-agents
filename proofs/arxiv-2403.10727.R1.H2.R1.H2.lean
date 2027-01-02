import OMAReductions.R_arxiv_2403_10727_R1_H2_R1
import Mathlib

open OMA.S_arxiv_2403_10727 DirectSum in
theorem OMA.solution : OMA.R_arxiv_2403_10727_R1_H2_R1.H2 := by
  classical
  intro R _ B ι G hG
  let H : Option ι → ModuleCat.{0} R := fun o => o.elim (.of R (B →₀ R)) G
  have h : ∀ o, IsGorensteinProjective R (H o)
    | none => OMA.R_arxiv_2403_10727_R1.isGorensteinProjective_of_projective R (B →₀ R)
    | some i => hG i
  unfold IsGorensteinProjective at h
  choose C e using h
  let _ := fun i => (C i).addCommGroup
  let _ := fun i => (C i).module
  let _ := fun i => (C i).projective
  refine ⟨⟨fun n => ⨁ i, (C i).P n, fun n => lmap fun i => (C i).d n,
    fun n => by simp only [ker_lmap, range_lmap, (C _).exact], fun Q _ _ _ n f hf => ?_⟩,
    ⟨(lequivProdDirectSum (α := (H ·)) R).symm ≪≫ₗ
      .ofInjective (lmap fun i => (LinearMap.ker ((C i).d 0)).subtype ∘ₗ (e i).some.toLinearMap)
        ((lmap_injective _).2 fun i => Subtype.val_injective.comp (e i).some.injective) ≪≫ₗ
      .ofEq _ _ (by simp [range_lmap, ker_lmap, LinearMap.range_comp])⟩⟩
  choose g hg using fun i => (C i).hom_exact Q n (f ∘ₗ lof R _ (fun j => (C j).P _) i) (by
    ext x
    simpa using LinearMap.congr_fun hf (lof R _ _ i x))
  exact ⟨toModule R _ Q g, linearMap_ext R fun i => by
    ext x
    simpa using LinearMap.congr_fun (hg i) x⟩
