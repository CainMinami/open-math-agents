-- corrects: mo-360759
import Mathlib

/-! Source: https://mathoverflow.net/questions/360759 -/

namespace OMA.S_mo_360759_c2

open Matrix

/-- Squared variation across edges, counting each undirected edge once. -/
noncomputable def energy {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) : ℝ :=
  (∑ u, ∑ v, if G.Adj u v then (x u - x v) ^ 2 else 0) / 2

/-- Laplacian modes give Fourier inversion and Parseval. Each eigenvalue measures
the edge variation of its unit mode, and weights that mode's contribution to
the total edge variation of any signal. -/
theorem main : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∃ (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (freq : V → ℝ),
      (∀ j, G.lapMatrix ℝ *ᵥ ⇑(b j) = freq j • ⇑(b j)) ∧
      (∀ j, 0 ≤ freq j ∧ energy G ⇑(b j) = freq j) ∧
      ∀ x : EuclideanSpace ℝ V,
        (∑ j, b.repr x j • b j) = x ∧
        (∑ j, ‖b.repr x j‖ ^ 2) = ‖x‖ ^ 2 ∧
        (G.lapMatrix ℝ) *ᵥ ⇑x = (∑ j, (freq j * b.repr x j) • ⇑(b j)) ∧
        energy G ⇑x = ∑ j, freq j * (b.repr x j) ^ 2 := by sorry

end OMA.S_mo_360759_c2
