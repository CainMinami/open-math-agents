import OMAStatements.S_mo_208392_c2
import Mathlib

namespace W11Root

open Polynomial OMA.S_mo_208392_c2

lemma one_step {ι R M N : Type} [Fintype ι] [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (i : ι) (y : N) :
    rootCharpoly P (P.coreflection i y) = rootCharpoly P y := by
  unfold rootCharpoly
  have h : ∀ j, P.toLinearMap (P.root j) (P.coreflection i y) =
      P.toLinearMap (P.root (P.reflectionPerm i j)) y := by
    intro j
    have := P.flip.coroot'_reflection (i := i) (j := j) y
    rw [← P.coreflection_eq_flip_reflection] at this
    simpa using this
  simp only [h]
  exact Fintype.prod_equiv (P.reflectionPerm i) _ _ (fun _ => rfl)

end W11Root

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_208392_c2.main := by
  intro ι R M N _ _ _ _ _ _ _ P
  refine ⟨fun y => ⟨?_, ?_⟩, fun l y => ?_⟩
  · exact monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  · unfold OMA.S_mo_208392_c2.rootCharpoly
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    simp
  · induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldr_cons, W11Root.one_step, ih]
