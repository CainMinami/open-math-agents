import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Step H2 of the reduction PoincareConjecture.poincare_conjecture.R1.H2.R1.H1.R1.H2.R1.H1.R1

The map from the pushout of the singular chain complexes of `U` and `V` over `U ∩ V` to the
singular chain complex of `U ∪ V` is a monomorphism.

The square of spaces is a pullback with injective legs, hence so is the square of sets of
singular `n`-simplices, and the map out of their pushout is injective. Both `sigmaConst` and
evaluation at `n` preserve pushouts, so the two pushout comparison maps identify the degree `n`
component with the image of that injection under `sigmaConst`. Only Mathlib is used.
-/

open CategoryTheory Limits in
theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro X _ U V C i j l r h
  have hpb : IsPullback i j l r := .of_isLimit' ⟨rfl⟩ <| PullbackCone.IsLimit.mk _
    (fun s => TopCat.ofHom ⟨fun x => ⟨(s.fst x).1, (s.fst x).2,
      Set.mem_of_eq_of_mem congr(($(s.condition) x).1) (s.snd x).2⟩, by fun_prop⟩)
    (fun _ => rfl) (fun s => by ext x; exact congr(($(s.condition) x).1))
    (fun _ _ h₁ _ => by ext x; exact congr(($h₁ x).1))
  have : Mono l := ConcreteCategory.mono_of_injective _ (Set.inclusion_injective (by simp))
  have : Mono r := ConcreteCategory.mono_of_injective _ (Set.inclusion_injective (by simp))
  refine HomologicalComplex.mono_of_mono_f _ fun n => ?_
  let G := TopCat.toSSet ⋙ (evaluation _ _).obj (.op (.mk n))
  let F := sigmaConst.obj (AddCommGrpCat.of ℤ)
  have hG := hpb.map G
  have := Types.mono_of_isPushout_of_isPullback (IsPushout.of_hasPushout _ _) hG
    (pushout.inl_desc _ _ hG.w) (pushout.inr_desc _ _ _)
    fun _ _ _ _ h => (mono_iff_injective _).1 inferInstance h
  show Mono ((HomologicalComplex.eval _ _ n).map _)
  rw [(IsIso.eq_inv_comp _).2 ((pushoutComparison_map_desc _ _ _ h).trans
    (pushoutComparison_map_desc F _ _ hG.w).symm)]
  exact mono_comp' inferInstance (inferInstanceAs
    (Mono (pushoutComparison F _ _ ≫ F.map (pushout.desc _ _ hG.w))))
