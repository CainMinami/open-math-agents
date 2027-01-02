-- corrects: mo-366309
import Mathlib

/-!
MathOverflow 366309. Dense embeddings into Euclidean space.
For each radius and accuracy choose a finite subset of the source.
Every finite configuration must admit a placement respecting the distortion
bounds and making each requested subset a net for its prescribed ball.
Placements of different configurations need not agree. Only finitely many
net requirements need be tested at once. Outside s and the finitely many requested pools,
g can always be set to zero. The topological version allows
a change of compatible metric, represented by a homeomorphic metric space.
-/
namespace OMA.S_mo_366309_c2
open Topology Metric
open scoped NNReal

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def FiniteTest (X : Type) [MetricSpace X] (d : ℕ) (L K : ℝ≥0) : Prop :=
  ∃ (o : X) (pool : ℝ × ℝ → Finset X),
    ∀ (s : Finset X) (t : Finset (ℝ × ℝ)), ∃ g : X → E d,
      (∀ x, dist (g x) 0 ≤ L * dist x o) ∧
      (∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ L * dist x y ∧
        dist x y ≤ K * dist (g x) (g y)) ∧
      ∀ p ∈ t, 0 < p.2 → ∀ z ∈ closedBall (0 : E d) p.1,
        ∃ x ∈ pool p, dist z (g x) ≤ p.2

theorem main : ∀ (d : ℕ), 0 < d → ∀ (X : Type) [MetricSpace X],
    (∀ L K : ℝ≥0, (∃ f : X → E d, DenseRange f ∧ LipschitzWith L f ∧ AntilipschitzWith K f)
      ↔ FiniteTest X d L K) ∧
    ((∃ f : X → E d, DenseRange f ∧ IsEmbedding f) ↔
      ∃ (Y : Type) (m : MetricSpace Y), letI := m
        Nonempty (X ≃ₜ Y) ∧ FiniteTest Y d 1 1) := by sorry

end OMA.S_mo_366309_c2
