-- corrects: mo-402419
import Mathlib

/-!
Quadratic fields with abelian Hilbert class field, https://mathoverflow.net/questions/402419
Credit: @pankajarm

Background result: the criterion in Jeremy Rouse's comment, which decides which fields such a database must list. Let K be a
quadratic field and σ the nontrivial automorphism. `main` proves: (1) σ sends every ideal class of K to its inverse;
(2) if L/ℚ is a finite Galois extension containing K, with an isomorphism art : Cl(K) ≃ Gal(L/K) that commutes with the actions
of Gal(L/ℚ) (action on classes, conjugation on Gal(L/K)), then Gal(L/ℚ) is abelian iff every class has square 1;
(3) such data exist with L = K when Cl(K) is trivial. By class field theory the Hilbert class field L with its Artin map has the
property assumed in (2); that fact is an input here and is not proved. No database is given.
-/

namespace OMA.S_mo_402419_c2

open NumberField

/-- The action of an automorphism of `K` on the ideal class group of `K`. -/
noncomputable def classAct {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) :
    ClassGroup (𝓞 K) ≃* ClassGroup (𝓞 K) :=
  ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv)

/-- `art (σ c) = τ ∘ art c ∘ τ⁻¹` whenever `τ ∈ Gal(L/ℚ)` restricts to `σ` on `K`. -/
def Equivariant {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (art : ClassGroup (𝓞 K) ≃* (L ≃ₐ[K] L)) : Prop :=
  ∀ (τ : L ≃ₐ[ℚ] L) (σ : K ≃ₐ[ℚ] K), (∀ x : K, τ (algebraMap K L x) = algebraMap K L (σ x)) →
    ∀ (c : ClassGroup (𝓞 K)) (y : L), art (classAct σ c) (τ y) = τ (art c y)

theorem main : ∀ (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K],
    (∀ σ : K ≃ₐ[ℚ] K, σ ≠ 1 → ∀ c : ClassGroup (𝓞 K), classAct σ c = c⁻¹) ∧
    (∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois ℚ L]
      (art : ClassGroup (𝓞 K) ≃* (L ≃ₐ[K] L)), Equivariant art →
        ((∀ x y : L ≃ₐ[ℚ] L, x * y = y * x) ↔ ∀ c : ClassGroup (𝓞 K), c ^ 2 = 1)) ∧
    ((∀ c : ClassGroup (𝓞 K), c = 1) →
      ∃ art : ClassGroup (𝓞 K) ≃* (K ≃ₐ[K] K), Equivariant art) := by sorry

end OMA.S_mo_402419_c2
