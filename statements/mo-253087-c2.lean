-- corrects: mo-253087
import Mathlib

/-!
When do geodesics reconverge?, https://mathoverflow.net/questions/253087
Credit: @pankajarm
Partial answer: M is the unit sphere of a real inner product space E and N = M ∩ V is a great subsphere
(V a submodule with orthogonal projection, V and its complement both nonzero). `flow V t (p, u) = cos t • p + sin t • u`,
for p ∈ N and u a unit vector of V⊥, is the time-t normal geodesic flow. `main` proves: these curves lie in M, start
at p with velocity u, have unit speed and satisfy γ'' = -γ; the time-t front is {x ∈ M : ‖P_V x‖ = |cos t|}; the flow
is injective at time t iff t is not a multiple of π/2; at odd multiples of π/2 the front is exactly the great subsphere
M ∩ V⊥, and at multiples of π it is N again. So two normal geodesics
meet at time t exactly when t is a multiple of π/2. (M ∩ V⊥ has codimension dim V in M; dimensions are not in `main`.)
Other manifolds M and other submanifolds N are not covered. The comments (Michor, Bryant, McKay) point to the
literature on focal points, isoparametric submanifolds and the Blaschke conjecture.
-/

namespace OMA.S_mo_253087_c2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The great subsphere cut out of the unit sphere by `V`. -/
def greatSphere (V : Submodule ℝ E) : Set E := {x | x ∈ V ∧ ‖x‖ = 1}

/-- Time-`t` normal geodesic flow from `greatSphere V`, on pairs (foot point, unit normal). -/
noncomputable def flow (V : Submodule ℝ E) (t : ℝ) (q : greatSphere V × greatSphere Vᗮ) : E :=
  Real.cos t • (q.1 : E) + Real.sin t • (q.2 : E)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (V : Submodule ℝ E)
      [V.HasOrthogonalProjection], V ≠ ⊥ → Vᗮ ≠ ⊥ →
      (∀ q : greatSphere V × greatSphere Vᗮ,
        flow V 0 q = q.1 ∧ deriv (fun t => flow V t q) 0 = q.2 ∧
        ∀ t, ‖flow V t q‖ = 1 ∧ ‖deriv (fun t => flow V t q) t‖ = 1 ∧
          deriv (deriv fun t => flow V t q) t = -flow V t q) ∧
      (∀ t, Set.range (flow V t) = {x | ‖x‖ = 1 ∧ ‖V.starProjection x‖ = |Real.cos t|}) ∧
      (∀ t, Function.Injective (flow V t) ↔ ¬ ∃ k : ℤ, t = k * (Real.pi / 2)) ∧
      (∀ k : ℤ, Set.range (flow V (k * Real.pi + Real.pi / 2)) = greatSphere Vᗮ) ∧
      (∀ k : ℤ, Set.range (flow V (k * Real.pi)) = greatSphere V) := by sorry

end OMA.S_mo_253087_c2
