-- corrects: mo-323166
import Mathlib

/-!
Source: https://mathoverflow.net/questions/323166

For an affine scheme, restrict scalars on the total module of a chain complex
along a tangent vector at p. The degree-lowering term of the resulting action
recovers the tangent vector whenever the differential is nonzero.
-/

namespace OMA.S_mo_323166_c2

open scoped DualNumber DirectSum

def DerivationAt {K A : Type} [Field K] [CommRing A] [Algebra K A] (p : A →ₐ[K] K) :=
  {D : A →ₗ[K] K // ∀ a b, D (a * b) = p a * D b + D a * p b}

def LiftAt {K A : Type} [Field K] [CommRing A] [Algebra K A] (p : A →ₐ[K] K) :=
  {f : A →ₐ[K] DualNumber K // ∀ a, (f a).fst = p a}

theorem main : ∀ {K A : Type} [Field K] [CommRing A] [Algebra K A] (p : A →ₐ[K] K),
    ∃ E : LiftAt p ≃ DerivationAt p, (∀ f a, (E f).val a = (f.val a).snd) ∧
    ∀ (M : ℤ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
      (d : ∀ i : ℤ, M i →ₗ[K] M (i - 1)),
      (∀ i (x : M i), d (i - 1) (d i x) = 0) →
      ∃! ρ : DualNumber K →ₐ[K] Module.End K (⨁ i, M i),
        (∀ i (x : M i), ρ DualNumber.eps (DirectSum.lof K ℤ M i x) =
          DirectSum.lof K ℤ M (i - 1) (d i x)) ∧
        (∀ (f : LiftAt p) a i (x : M i),
          (ρ.comp f.val) a (DirectSum.lof K ℤ M i x) =
            p a • DirectSum.lof K ℤ M i x +
            (E f).val a • DirectSum.lof K ℤ M (i - 1) (d i x)) ∧
        (∀ f g : LiftAt p, ρ.comp f.val = ρ.comp g.val ↔
          f = g ∨ ∀ i (x : M i), d i x = 0) := by sorry

end OMA.S_mo_323166_c2
