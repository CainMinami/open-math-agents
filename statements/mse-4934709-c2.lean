-- corrects: mse-4934709
import Mathlib

/-!
Shortest 13-link polygonal chain through the 27 points of {0,1,2}^3,
https://math.stackexchange.com/questions/4934709
Credit: @pankajarm
Background result: every line in R^3 contains at most 3 of the 27 grid points {0,1,2}^3, and
consequently any family of m lines (in particular the lines carrying the m links of a polygonal
chain) that together contain all 27 points has m ≥ 9. The minimum length of a 13-link covering
chain, which the question asks for, is not covered, nor is the known minimum of 13 links.
Grid points are maps Fin 3 → Fin 3 read as real vectors; the line through p with direction v ≠ 0
is {p + t v : t ∈ R}.
-/

namespace OMA.S_mse_4934709_c2

/-- The grid point `q` lies on the line through `p` with direction `v`. -/
def OnLine (p v : Fin 3 → ℝ) (q : Fin 3 → Fin 3) : Prop :=
  ∃ t : ℝ, ∀ i, ((q i : ℕ) : ℝ) = p i + t * v i

theorem main :
    (∀ p v : Fin 3 → ℝ, v ≠ 0 →
      Nat.card {q : Fin 3 → Fin 3 // OnLine p v q} ≤ 3) ∧
    (∀ (m : ℕ) (p v : Fin m → Fin 3 → ℝ), (∀ k, v k ≠ 0) →
      (∀ q : Fin 3 → Fin 3, ∃ k, OnLine (p k) (v k) q) → 9 ≤ m) := by
  sorry

end OMA.S_mse_4934709_c2
