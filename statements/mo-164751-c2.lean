-- corrects: mo-164751
import Mathlib

/-!
https://mathoverflow.net/questions/164751/are-conditioning-and-marginalizing-adjoint

We use deterministic changes of observation, including coarsenings. The output
space X stays fixed. A joint law can be pushed along f × id, and a conditional
law after coarsening describes the resulting mixture. Only the joint law matters
for arrows between kernel presentations, so null-set choices are immaterial.
-/

namespace OMA.S_mo_164751_c2

open CategoryTheory MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

structure Law where
  Y : Type
  [space : MeasurableSpace Y]
  ν : Measure Y
  [prob : IsProbabilityMeasure ν]

instance (A : Law) : MeasurableSpace A.Y := A.space
instance (A : Law) : IsProbabilityMeasure A.ν := A.prob

instance : Category Law where
  Hom A B := { f : A.Y → B.Y // MeasurePreserving f A.ν B.ν }
  id A := ⟨id, MeasurePreserving.id A.ν⟩
  comp f g := ⟨g.val ∘ f.val, g.property.comp f.property⟩

variable (X : Type) [MeasurableSpace X]

structure Joint where
  base : Law
  μ : Measure (base.Y × X)
  [prob : IsProbabilityMeasure μ]
  marginal : μ.fst = base.ν

instance (A : Joint X) : IsProbabilityMeasure A.μ := A.prob

instance : Category (Joint X) where
  Hom A B := { f : A.base ⟶ B.base //
    MeasurePreserving (Prod.map f.val id) A.μ B.μ }
  id A := ⟨𝟙 A.base, MeasurePreserving.id A.μ⟩
  comp f g := ⟨f.val ≫ g.val, g.property.comp f.property⟩

def marginalize : Joint X ⥤ Law where
  obj A := A.base
  map f := f.val

/-- The joint field records the result of sampling Y and then X given Y.
It is determined by the base and the Markov kernel. -/
structure Presentation extends Joint X where
  κ : Kernel base.Y X
  [markov : IsMarkovKernel κ]
  sample : base.ν ⊗ₘ κ = μ

instance (P : Presentation X) : IsMarkovKernel P.κ := P.markov

abbrev Conditional := InducedCategory (Joint X) (Presentation.toJoint (X := X))

def sampleBind : Conditional X ⥤ Joint X :=
  inducedFunctor (Presentation.toJoint (X := X))

/-- Marginalization admits neither adjoint for nontrivial standard Borel X,
so in particular no functor from marginals supplying conditionals can be
its adjoint. Retaining the marginal together with the conditional instead
gives an adjoint equivalence with sampling and binding. -/
theorem main : ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] [Nontrivial X],
    ¬ (marginalize X).IsLeftAdjoint ∧
    ¬ (marginalize X).IsRightAdjoint ∧
    ¬ Nonempty (MonadicRightAdjoint (marginalize X)) ∧
    (∀ P : Presentation X, P.μ.condKernel =ᵐ[P.base.ν] P.κ) ∧
    ∃ D : Joint X ⥤ Conditional X,
      D ⋙ sampleBind X = 𝟭 (Joint X) ∧
      D.IsEquivalence ∧ Nonempty (D ⊣ sampleBind X) ∧
      Nonempty (sampleBind X ⊣ D) ∧ Nonempty (MonadicRightAdjoint D) ∧
      Nonempty (MonadicRightAdjoint (sampleBind X)) := by sorry

end
end OMA.S_mo_164751_c2
