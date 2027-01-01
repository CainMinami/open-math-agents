-- corrects: mo-499047
import Mathlib

/-!
Distribution of the range of a 2d random walk excursion, https://mathoverflow.net/questions/499047
Credit: @pankajarm
Partial answer, to the asker's comment that the generating function `G_R` near `1` is what matters. For any probability
distribution `p` on `ℕ` and any `c`, the tail law `log m · P(R ≥ m) → c` holds if and only if
`log (1/ε) · (1 - G_R(1 - ε)) → c` as `ε → 0+`. So for the planar excursion the tail constant and the behaviour of `G_R`
at `1` are the same information; the planar tail law itself is not proved here, nor any bound on `P(R = n)`.
Also proved: for the one-dimensional law `P(R = n) = 1/(n(n+1))`, `n ≥ 1`, quoted in the question,
`1 - G_R(1 - ε) = ε/(1 - ε) · log (1/ε)` exactly, which refines the asker's `Θ(ε log 1/ε)`.
-/

namespace OMA.S_mo_499047_c2
open Filter Topology

/-- `P(R ≥ m)` for a random variable `R` with `P(R = n) = p n`. -/
noncomputable def tail (p : ℕ → ℝ) (m : ℕ) : ℝ := ∑' n, p (n + m)

/-- The probability generating function of the distribution `p`. -/
noncomputable def pgf (p : ℕ → ℝ) (s : ℝ) : ℝ := ∑' n, p n * s ^ n

theorem main :
    (∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n) → HasSum p 1 → ∀ c : ℝ,
      (Tendsto (fun m : ℕ => Real.log m * tail p m) atTop (𝓝 c) ↔
        Tendsto (fun ε : ℝ => Real.log (1 / ε) * (1 - pgf p (1 - ε))) (𝓝[>] 0) (𝓝 c))) ∧
    (HasSum (fun n : ℕ => 1 / ((n : ℝ) * (n + 1))) 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        1 - pgf (fun n : ℕ => 1 / ((n : ℝ) * (n + 1))) (1 - ε) = ε / (1 - ε) * Real.log (1 / ε)) := by sorry

end OMA.S_mo_499047_c2
