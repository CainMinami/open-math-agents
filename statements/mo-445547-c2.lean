-- corrects: mo-445547
import Mathlib

/-!
# Local sections in general position

https://mathoverflow.net/questions/445547

We use an arbitrary compatible metric on the compact manifold. A disk is
the inverse image in a chart of a closed ball contained in its target.
The sup norm on the coordinate space gives topological closed disks.
Both coordinate radii and distances within each disk can be made arbitrarily
small. The independence condition includes points on the disk boundaries.
-/

namespace OMA.S_mo_445547_c2

open Bundle Metric

abbrev Coord (d : ℕ) := Fin d → ℝ

def SmallDisk {M : Type} [MetricSpace M] (d : ℕ) [ChartedSpace (Coord d) M]
    (ε : ℝ) (D : Set M) : Prop :=
  IsCompact D ∧ (∀ x ∈ D, ∀ y ∈ D, dist x y < ε) ∧
  ∃ (a : M) (z : Coord d) (r : ℝ), 0 < r ∧ r < ε ∧
    closedBall z r ⊆ (chartAt (Coord d) a).target ∧
    D = (chartAt (Coord d) a).symm '' closedBall z r

theorem main : ∀ (d n : ℕ) (M : Type) [MetricSpace M] [CompactSpace M]
    [ChartedSpace (Coord d) M] (E : M → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace (Coord n) E)] [FiberBundle (Coord n) E]
    [VectorBundle ℝ (Coord n) E] (ε : ℝ), 0 < ε →
    ∃ (I : Type) (_ : Finite I) (D : I → Set M) (s : I → ∀ x, E x),
      (∀ i, SmallDisk d ε (D i)) ∧
      (∀ x, ∃ i, x ∈ interior (D i)) ∧
      (∀ i, ContinuousOn (fun x => TotalSpace.mk' (Coord n) x (s i x)) (D i)) ∧
      ∀ (p : ℕ), p ≤ n → ∀ (f : Fin (p+1) → I), Function.Injective f →
        ∀ x, (∀ j, x ∈ D (f j)) → AffineIndependent ℝ (fun j => s (f j) x) := by sorry

end OMA.S_mo_445547_c2
