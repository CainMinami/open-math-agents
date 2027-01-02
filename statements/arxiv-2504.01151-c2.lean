-- corrects: arxiv-2504.01151
import Mathlib

/-!
Phase Synchronization in Random Geometric Graphs on the 2D Sphere, https://arxiv.org/abs/2504.01151
Cecilia De Vita, Pablo Groisman and Ruojun Huang.

Question: "We conjecture a similar behavior for more general simply-connected closed Riemannian
manifolds but we expect global synchronization to fail if the manifold is not simply-connected, as was shown in [11] and suggested in [9]."
Here the Kuramoto system `u_i' = Σ_j a_ij sin(u_j - u_i)` lives on a geometric graph of points of
the manifold, and global synchronization means that its energy has no stable state (local minimum)
other than full synchronization.

Background result (known facts, not progress on the conjecture), two facts about every such graph, no randomness needed:
1. in any metric space, if the `m` nodes have all mutual distances below the connection radius
   (for example, if the radius exceeds the diameter of the manifold), then every local minimum of the
   energy is fully synchronized;
2. on the unit circle, which is not simply connected, with `n ≥ 5` equally spaced nodes and any
   connection radius `r ≤ √2` that joins consecutive nodes, the once-twisted state `u_j = 2πj/n` is
   a local minimum of the energy, strict up to a common shift of the phases, and is not synchronized.
So the connection radius of the conjecture is settled only when it is large. Small radius on a
simply-connected manifold, which is the main case, is not treated and stays open. Random nodes on the
circle are not treated either; for them the paper cites De Vita, Fernández Bonder and Groisman [11].

Both facts are standard: see Taylor (2012) for complete graphs and Wiley, Strogatz and Girvan (2006)
for twisted states on rings. The energy is formula (1.2) of the paper, with weight one on each edge.
The parent only stated that maps from the sphere to the circle lift to the line.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2504_01151_c2

open Topology Filter

/-- Edge weights of the geometric graph with nodes `x` and connection radius `r`. -/
noncomputable def weight {ι M : Type} [MetricSpace M] (x : ι → M) (r : ℝ) (i j : ι) : ℝ :=
  open Classical in if i ≠ j ∧ dist (x i) (x j) < r then 1 else 0

/-- The Kuramoto energy `(1/2) Σ_ij a_ij (1 - cos (u_j - u_i))`. -/
noncomputable def energy {ι : Type} [Fintype ι] (a : ι → ι → ℝ) (u : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, a i j * (1 - Real.cos (u j - u i))

/-- All phases agree modulo `2π`. -/
def Synchronized {ι : Type} (u : ι → ℝ) : Prop :=
  ∀ i j, (u i : Real.Angle) = (u j : Real.Angle)

/-- The once-twisted state on `n` nodes. -/
noncomputable def twisted (n : ℕ) (j : ZMod n) : ℝ := 2 * Real.pi * (j.val : ℝ) / n

/-- `n` equally spaced nodes on the unit circle. -/
noncomputable def ring (n : ℕ) (j : ZMod n) : Circle := Circle.exp (twisted n j)

theorem main :
    (∀ (M : Type) [MetricSpace M] (m : ℕ) (x : Fin m → M) (r : ℝ),
      (∀ i j, dist (x i) (x j) < r) →
      ∀ u : Fin m → ℝ, IsLocalMin (energy (weight x r)) u → Synchronized u) ∧
    (∀ (n : ℕ) [NeZero n], 5 ≤ n → ∀ r : ℝ,
      dist (ring n 0) (ring n 1) < r → r ≤ √2 →
      IsLocalMin (energy (weight (ring n) r)) (twisted n) ∧
      (∀ᶠ w in 𝓝 (twisted n),
        energy (weight (ring n) r) w ≤ energy (weight (ring n) r) (twisted n) →
          ∃ c : ℝ, ∀ j, w j = twisted n j + c) ∧
      ¬ Synchronized (twisted n)) := by sorry

end OMA.S_arxiv_2504_01151_c2
