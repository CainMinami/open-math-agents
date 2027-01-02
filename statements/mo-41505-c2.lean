-- corrects: mo-41505
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Manifold ContDiff

namespace OMA.S_mo_41505_c2

/-!
MathOverflow 41505 asks which monomorphisms represent geometric subobjects.
We use locally closed subschemes and embedded submanifolds. Over ℂ the
differentiability in all charts is complex differentiability.
-/

/-- Finite-dimensional Hausdorff second-countable manifolds without boundary.
The model space can vary from object to object. -/
structure Mfd (K : Type) [RCLike K] where
  E : Type
  [norm : NormedAddCommGroup E]
  [space : NormedSpace K E]
  [fin : FiniteDimensional K E]
  M : Type
  [top : TopologicalSpace M]
  [haus : T2Space M]
  [countable : SecondCountableTopology M]
  [charts : ChartedSpace E M]
  [smooth : IsManifold 𝓘(K, E) ∞ M]

variable {K : Type} [RCLike K]

instance (X : Mfd K) : NormedAddCommGroup X.E := X.norm
instance (X : Mfd K) : NormedSpace K X.E := X.space
instance (X : Mfd K) : FiniteDimensional K X.E := X.fin
instance (X : Mfd K) : TopologicalSpace X.M := X.top
instance (X : Mfd K) : T2Space X.M := X.haus
instance (X : Mfd K) : SecondCountableTopology X.M := X.countable
instance (X : Mfd K) : ChartedSpace X.E X.M := X.charts
instance (X : Mfd K) : IsManifold 𝓘(K, X.E) ∞ X.M := X.smooth

abbrev Maps (X Y : Mfd K) :=
  ContMDiffMap 𝓘(K, X.E) 𝓘(K, Y.E) X.M Y.M ∞

instance : Category (Mfd K) where
  Hom := Maps
  id _ := ⟨id, contMDiff_id⟩
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev euclidean (K E : Type) [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
    [FiniteDimensional K E] [SecondCountableTopology E] : Mfd K where
  E := E
  M := E

/-- Compactness supplies the topological embedding condition for an injective
immersion. The cusp shows that cancellation alone cannot guarantee full rank. -/
def ManifoldResults (K : Type) [RCLike K] [SecondCountableTopology K] : Prop :=
  (∀ (X Y : Mfd K) (f : Maps X Y),
    (Mono (C := Mfd K) (X := X) (Y := Y) f ↔ Function.Injective f) ∧
    (CompactSpace X.M →
      (Manifold.IsSmoothEmbedding 𝓘(K, X.E) 𝓘(K, Y.E) ∞ f ↔
        Mono (C := Mfd K) (X := X) (Y := Y) f ∧
          Manifold.IsImmersion 𝓘(K, X.E) 𝓘(K, Y.E) ∞ f))) ∧
  (∃ f : Maps (euclidean K K) (euclidean K (K × K)),
    (∀ t : K, f t = (t ^ 2, t ^ 3)) ∧
    Mono (C := Mfd K) (X := euclidean K K) (Y := euclidean K (K × K)) f ∧
    ¬ Function.Injective (mfderiv 𝓘(K, K) 𝓘(K, K × K) (fun t : K => f t) 0))

theorem main :
    (∀ (X Y : Scheme.{0}) (f : X ⟶ Y),
      (Mono f ↔ IsIso (pullback.diagonal f)) ∧
      (Mono f → UniversallyInjective f) ∧
      (AlgebraicGeometry.IsImmersion f ↔
        Mono f ∧ ∃ (Z : Scheme.{0}) (i : X ⟶ Z) (j : Z ⟶ Y),
          IsClosedImmersion i ∧ IsOpenImmersion j ∧ i ≫ j = f)) ∧
    ManifoldResults ℝ ∧ ManifoldResults ℂ := by
  sorry

end OMA.S_mo_41505_c2
