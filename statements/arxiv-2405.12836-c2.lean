-- corrects: arxiv-2405.12836
import Mathlib

/-!
Aircraft Conflict Resolution: A Benchmark Generator, https://arxiv.org/abs/2405.12836 (Mercedes Pelegrin, Martina Cerulli)
Credit: @pankajarm
The source asks how the different optimization models for aircraft conflict resolution compare on common instances.
This is a partial answer about exactness, not about running time. For n aircraft in the plane whose velocities are the decision
variables (speeds at most V), `main` compares the exact model "distance at least D at every time t ≥ 0" (infinitely many
nonlinear constraints) with a mixed-integer model that has one binary variable and two big-M constraints, linear in the
velocities, per pair. For every instance that starts separated, both models have exactly the same feasible velocities, and
for each fixed choice of the binaries the feasible set is convex. So for every objective both models have the same optimum, with
the explicit constant M = 2V|p i - p j|^2. Linear disjunctions of this kind are a standard modelling idea in this field.
Computational comparison of solvers on benchmark instances is not covered.
-/

namespace OMA.S_arxiv_2405_12836_c2

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The exact model: any two aircraft stay at distance at least `D` at all times `t ≥ 0`. -/
def Separated {n : ℕ} (p : Fin n → Plane) (D : ℝ) (v : Fin n → Plane) : Prop :=
  ∀ i j, i < j → ∀ t : ℝ, 0 ≤ t → D ≤ dist (p i + t • v i) (p j + t • v j)

def dot (x w : Plane) : ℝ := x 0 * w 0 + x 1 * w 1
def cross (x w : Plane) : ℝ := x 0 * w 1 - x 1 * w 0

/-- The mixed-integer model: for each pair, the binary `z i j` switches off one of two inequalities linear in `v`. -/
def BigM {n : ℕ} (p : Fin n → Plane) (D V : ℝ) (z : Fin n → Fin n → ℝ) (v : Fin n → Plane) : Prop :=
  ∀ i j, i < j →
    -(2 * V * ‖p i - p j‖ ^ 2) * z i j ≤
      D * dot (p i - p j) (v i - v j) + √(‖p i - p j‖ ^ 2 - D ^ 2) * cross (p i - p j) (v i - v j) ∧
    -(2 * V * ‖p i - p j‖ ^ 2) * (1 - z i j) ≤
      D * dot (p i - p j) (v i - v j) - √(‖p i - p j‖ ^ 2 - D ^ 2) * cross (p i - p j) (v i - v j)

theorem main : ∀ (n : ℕ) (p : Fin n → Plane) (D V : ℝ), 0 < D → (∀ i j, i < j → D ≤ dist (p i) (p j)) →
    (∀ v : Fin n → Plane, (∀ i, ‖v i‖ ≤ V) →
      (Separated p D v ↔ ∃ z : Fin n → Fin n → ℝ, (∀ i j, z i j = 0 ∨ z i j = 1) ∧ BigM p D V z v)) ∧
    (∀ z : Fin n → Fin n → ℝ, Convex ℝ {v : Fin n → Plane | (∀ i, ‖v i‖ ≤ V) ∧ BigM p D V z v}) := by sorry

end OMA.S_arxiv_2405_12836_c2
