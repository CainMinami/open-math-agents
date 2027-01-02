-- corrects: mo-455463
import Mathlib

/-!
Non-uniqueness of solutions to a simple nonlinear elliptic PDE in R^n, https://mathoverflow.net/questions/455463
Credit: @pankajarm
Answer to the question: no, the solution is not unique for `f ∈ L²(ℝ³)`. `main` gives a smooth `f ∈ L²(ℝ³)` and two
different smooth `u, v` that both solve `-Δu = ∂ₓ(u² + f)` at every point, both tend to `0` at infinity, and both lie in
the asker's energy class (`u ∈ L⁶`, all first derivatives in `L²`). `pd i` is the i-th partial derivative and `x` is
coordinate `0`. The functions are explicit: with `s = 1 + |x|²`, `W = x s^(-2/5)` and `p = -ΔW / ∂ₓW`, they are
`u, v = (p ± ∂ₓW) / 2`. Nothing is claimed about small `f`, about other equations, or about `f` in `L^(3/2)`.
-/

namespace OMA.S_mo_455463_c2

open MeasureTheory Filter Topology
open scoped ContDiff

/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The `i`-th partial derivative of `g`. -/
noncomputable def pd (i : Fin 3) (g : E3 → ℝ) (x : E3) : ℝ :=
  fderiv ℝ g x (EuclideanSpace.single i 1)

/-- The Laplacian: the sum of the second partial derivatives. -/
noncomputable def lap (g : E3 → ℝ) (x : E3) : ℝ := ∑ i, pd i (pd i g) x

/-- `u` is a smooth solution of `-Δu = ∂ₓ(u² + f)` in the energy class, vanishing at infinity. -/
structure IsSolution (f u : E3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  memL6 : MemLp u 6 volume
  gradL2 : ∀ i, MemLp (pd i u) 2 volume
  decay : Tendsto u (cocompact E3) (𝓝 0)
  eqn : ∀ x, -lap u x = pd 0 (fun y => u y ^ 2 + f y) x

theorem main : ∃ f u v : E3 → ℝ, ContDiff ℝ ∞ f ∧ MemLp f 2 volume ∧
    IsSolution f u ∧ IsSolution f v ∧ u ≠ v := by sorry

end OMA.S_mo_455463_c2
