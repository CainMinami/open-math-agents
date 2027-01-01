-- corrects: mo-372590
import Mathlib

/-!
# Existence of symmetric perfect forms on finite projective modules

Source: https://mathoverflow.net/questions/372590

Over an affine base where 2 is invertible, the vector bundle must be
isomorphic to the image of a self-adjoint projector on a trivial hyperbolic
bundle. This criterion applies in particular to finite projective modules
of Kähler differentials over algebras over fields of characteristic ≠ 2.
-/

namespace OMA.S_mo_372590_c2

/-- The standard hyperbolic space on a free module of rank n. -/
abbrev H (R : Type) [CommRing R] (n : ℕ) :=
  (Fin n → R) × Module.Dual R (Fin n → R)

/-- The split form, fixed independently of the module in question. -/
def pairing {R : Type} [CommRing R] {n : ℕ} (z w : H R n) : R :=
  z.2 w.1 + w.2 z.1

/-- A split embedding with self-adjoint projector characterizes existence
in all ranks. The retraction equation makes the composite idempotent. -/
theorem main : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M], IsUnit (2 : R) →
    ((∃ B : M →ₗ[R] M →ₗ[R] R, (∀ x y, B x y = B y x) ∧ Function.Bijective B) ↔
      ∃ (n : ℕ) (i : M →ₗ[R] H R n) (r : H R n →ₗ[R] M),
        (∀ x, r (i x) = x) ∧
        ∀ z w, pairing (i (r z)) w = pairing z (i (r w))) := by
  sorry

end OMA.S_mo_372590_c2
