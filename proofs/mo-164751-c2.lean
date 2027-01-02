import OMAStatements.S_mo_164751_c2

open CategoryTheory MeasureTheory ProbabilityTheory OMA.S_mo_164751_c2
open scoped ProbabilityTheory

noncomputable section
namespace MarginalProof

variable {X : Type} [MeasurableSpace X]

lemma invariantLaw {A B : Joint X} (f : A ⟶ B) : A.μ.snd = B.μ.snd := by
  unfold Measure.snd
  rw [← f.property.map_eq, Measure.map_map measurable_snd f.property.measurable]
  rfl

def point (x : X) : Joint X where
  base := { Y := Unit, ν := Measure.dirac () }
  μ := Measure.dirac ((), x)
  marginal := Measure.map_dirac' measurable_fst ((), x)

variable [StandardBorelSpace X] [Nontrivial X]

omit [Nontrivial X] in
lemma different {x y : X} (h : x ≠ y) : (point x).μ.snd ≠ (point y).μ.snd := by
  change (Measure.dirac ((), x)).map Prod.snd ≠ (Measure.dirac ((), y)).map Prod.snd
  rw [Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd]
  exact dirac_ne_dirac h

lemma noLeft : ¬ (marginalize X).IsLeftAdjoint := by
  rintro ⟨R, ⟨a⟩⟩
  obtain ⟨x,y,h⟩ := exists_pair_ne X
  exact different h ((invariantLaw (a.unit.app (point x))).trans
    (invariantLaw (a.unit.app (point y))).symm)

lemma noRight : ¬ (marginalize X).IsRightAdjoint := by
  rintro ⟨L, ⟨a⟩⟩
  obtain ⟨x,y,h⟩ := exists_pair_ne X
  exact different h ((invariantLaw (a.counit.app (point x))).symm.trans
    (invariantLaw (a.counit.app (point y))))

variable (X)

def condition : Joint X ⥤ Conditional X where
  obj A := (show Presentation X from
    { toJoint := A
      κ := A.μ.condKernel
      sample := by rw [← A.marginal]; exact A.μ.disintegrate _ })
  map f := InducedCategory.homMk f

def equiv : Joint X ≌ Conditional X :=
  CategoryTheory.Equivalence.mk (condition X) (sampleBind X) (Iso.refl _)
    (NatIso.ofComponents (fun P => InducedCategory.isoMk (Iso.refl ((sampleBind X).obj P)))
      (by
        intro P Q f
        apply InducedCategory.hom_ext
        exact (Category.comp_id f.hom).trans (Category.id_comp f.hom).symm))

end MarginalProof

open MarginalProof

theorem OMA.solution : type_of% @OMA.S_mo_164751_c2.main := by
  intro X m s n
  refine ⟨noLeft, noRight, ?_, ?_, condition X, rfl, (equiv X).isEquivalence_functor,
    ⟨(equiv X).toAdjunction⟩, ⟨(equiv X).symm.toAdjunction⟩, ?_, ?_⟩
  · rintro ⟨h⟩
    exact noRight (X := X) (by infer_instance)
  · intro P
    have h := condKernel_compProd P.base.ν P.κ
    simp only [P.sample] at h
    exact h
  · let _ : (condition X).IsEquivalence := (equiv X).isEquivalence_functor
    let _ : Reflective (condition X) := Reflective.mk (sampleBind X) (equiv X).symm.toAdjunction
    exact ⟨inferInstance⟩
  · let _ : (sampleBind X).IsEquivalence := (equiv X).symm.isEquivalence_functor
    let _ : Reflective (sampleBind X) := Reflective.mk (condition X) (equiv X).toAdjunction
    exact ⟨inferInstance⟩

end
