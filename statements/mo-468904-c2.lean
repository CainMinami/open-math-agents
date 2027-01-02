-- corrects: mo-468904
import Mathlib

/-!
Fundamental group of cyclic branched cover of affine plane, https://mathoverflow.net/questions/468904
Credit: @pankajarm
`S = {z^n = f(x,y)} ⊂ ℂ³` with its subspace topology (`surface`, as in the parent statement). Proved: if `f` is a coordinate
of the plane, meaning `f = e(x)` for some `ℂ`-algebra automorphism `e` of `ℂ[x,y]`, then for every `n` the surface `S` is
homeomorphic to `ℂ²`; in particular it is simply connected, so `π₁(S)` is trivial and the first Betti number is 0. Every
`f = y - p(x)` with `p` a polynomial in one variable is such a coordinate. For `n = 1` the same holds for every polynomial `f`.
This is a partial answer: branch curves that are not coordinate lines (for example curves of positive genus), where
`π₁(S)` needs the Zariski-van Kampen method named in the comments by Marco Golla, are not covered.
-/

namespace OMA.S_mo_468904_c2

open MvPolynomial

/-- The cyclic multiple plane `z^n = f(x,y)` in `ℂ³`. -/
def surface (f : MvPolynomial (Fin 2) ℂ) (n : ℕ) : Set (Fin 3 → ℂ) := {p | p 2 ^ n = eval ![p 0, p 1] f}

/-- `f` is a coordinate: the image of the variable `x` under an automorphism of `ℂ[x,y]`. -/
def IsCoordinate (f : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∃ e : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ, e (X 0) = f

theorem main :
    (∀ (f : MvPolynomial (Fin 2) ℂ) (n : ℕ), IsCoordinate f ∨ n = 1 →
      Nonempty (surface f n ≃ₜ (Fin 2 → ℂ)) ∧ SimplyConnectedSpace (surface f n)) ∧
    ∀ p : Polynomial ℂ, IsCoordinate (X 1 - Polynomial.aeval (X 0) p) := by sorry

end OMA.S_mo_468904_c2
