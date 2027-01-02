-- corrects: mo-100844
import Mathlib

/-!
# Pfaffian invariance under the action of GL_4 and SL_4 on alternating 4x4 matrices

Source: https://mathoverflow.net/questions/100844

The question asks why the Pfaffian `Pf(M)` is invariant under the congruence action
`B . M = B M B^T` of `SL_4(Z)` on alternating (skew-symmetric) 4x4 matrices, and why
`Pf(M x - N y)` is invariant under the simultaneous action of `SL_4(Z)` on pairs of
alternating 4x4 matrices.

What was wrong: the original statement `mo-100844` checked only a single elementary
transvection `Matrix.transvection 0 1 t` with fixed entry `t`.

What changed: this edition states the general Pfaffian transformation law
`pf (B * M * B^T) = B.det * pf M` over any commutative ring `R`, for all 4x4 matrices `B`
and all alternating 4x4 matrices `M` (`∀ i, M i i = 0` and `M^T = -M`), together with
the `SL_4` invariance of `pf M` and of every coefficient of the binary quartic/quadratic
pencil `pf (M * x - N * y)`, and the identity `(pf M)^2 = M.det`.
-/

namespace OMA.S_mo_100844_c2

/-- The Pfaffian of a 4x4 matrix. -/
def pf {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2

/-- A 4x4 matrix is alternating if its diagonal vanishes and it is skew-symmetric. -/
def IsAlt {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  (∀ i : Fin 4, M i i = 0) ∧ M.transpose = -M

/-- General congruence transformation law for the 4x4 Pfaffian, SL_4 invariance for single
matrices and pencils, and the determinant identity `pf(M)^2 = det(M)`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (B M N : Matrix (Fin 4) (Fin 4) R),
      IsAlt M → IsAlt N →
      pf (B * M * B.transpose) = B.det * pf M ∧
      pf M ^ 2 = M.det ∧
      (B.det = 1 → pf (B * M * B.transpose) = pf M) ∧
      (B.det = 1 → ∀ x y : R,
        pf (B * (x • M - y • N) * B.transpose) = pf (x • M - y • N)) := by
  sorry

end OMA.S_mo_100844_c2
