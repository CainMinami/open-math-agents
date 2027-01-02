-- corrects: erdos-662
import Mathlib

/-!
Erdős #662, threshold-count interpretation.
https://www.erdosproblems.com/662
https://www.ulam.ai/research/erdos662.pdf
https://github.com/lefttosolve2/open-math-agents/issues/225766

The source is ambiguous. We take the average-degree repair of the threshold
question in "Reconstructing a corrupted Erdős problem on small distances",
retaining the eventual quantifier of the parent. Each unordered pair contributes
twice, so the comparison with the per-point lattice count requires a factor
of |X|. This does not assert a unique historical interpretation.
-/

namespace OMA.S_erdos_662_c2

/-- Squared Euclidean distance in Cartesian coordinates. -/
def sqDist (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2

/-- In a unit basis at angle π/3 the squared norm is a² + ab + b².
Count all nonzero lattice vectors of length at most t for t ≥ 1.
In particular f(1) = 6, f(√3) = 12, f(2) = 18 and f(3) = 36. -/
noncomputable def f (t : ℝ) : ℕ :=
  {v : ℤ × ℤ | v ≠ 0 ∧
    ((v.1^2 + v.1*v.2 + v.2^2 : ℤ) : ℝ) ≤ t^2}.ncard

/-- Does every sufficiently large unit-separated planar set have average
degree at radius t at most that of the unit triangular lattice? -/
theorem main :
    ∀ t : ℝ, 1 ≤ t → ∃ N : ℕ, ∀ X : Finset (ℝ × ℝ), N ≤ X.card →
      (∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ sqDist p q) →
      ((X ×ˢ X).filter (fun e => e.1 ≠ e.2 ∧ sqDist e.1 e.2 ≤ t^2)).card ≤
        X.card * f t := by sorry

end OMA.S_erdos_662_c2
