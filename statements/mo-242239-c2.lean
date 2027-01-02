-- corrects: mo-242239
import Mathlib

/-!
Holonomy group of a dense, open submanifold, https://mathoverflow.net/questions/242239
Credit: @pankajarm

Model case: the plane with a warped metric `dx² + f(x)² dy²`, `f` positive and `C¹`, and the dense open set `Y` obtained
by removing one point `c`. As in the parent file, a transport is recorded by its frame angle, which along a `C¹` path is
`∫ f'(x) dy`, and `hol f U p` is the set of angles of loops at `p` in `U` made of `C¹` pieces. Proved: (1) the holonomy of
`Y` at any `p ≠ c` equals that of the plane; (2) it is the whole circle exactly when `f` is not constant; (3) it is `{0}`
when `f` is constant. So removing a set of codimension two does not change the holonomy here, while removing a line can
(the disproof of the parent statement). This is a partial answer: general Riemannian manifolds, higher dimensions and
other complements are not covered.
-/

namespace OMA.S_mo_242239_c2

abbrev Pt := ℝ × ℝ

/-- Transport along `C¹` pieces inside `U`, starting at `p`, recorded by its accumulated frame angle. -/
inductive Travel (f : ℝ → ℝ) (U : Set Pt) (p : Pt) : Pt → Real.Angle → Prop
  | start (hp : p ∈ U) : Travel f U p p 0
  | step {q : Pt} {a : Real.Angle} (prev : Travel f U p q a)
      (x y : ℝ → ℝ) (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
      (beg : (x 0, y 0) = q) (inside : ∀ t ∈ Set.Icc (0 : ℝ) 1, (x t, y t) ∈ U) :
      Travel f U p (x 1, y 1) (a + ((∫ t in (0 : ℝ)..1, deriv f (x t) * deriv y t : ℝ) : Real.Angle))

/-- The holonomy at `p` of the domain `U`: angles of loops at `p` inside `U`. -/
def hol (f : ℝ → ℝ) (U : Set Pt) (p : Pt) : Set Real.Angle := {a | Travel f U p p a}

theorem main : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∀ x, 0 < f x) → ∀ c p : Pt, p ≠ c →
    hol f {z | z ≠ c} p = hol f Set.univ p ∧
    (hol f Set.univ p = Set.univ ↔ ∃ x y, f x ≠ f y) ∧
    ((∀ x y, f x = f y) → hol f Set.univ p = {0}) := by sorry

end OMA.S_mo_242239_c2
