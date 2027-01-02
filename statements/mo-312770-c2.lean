-- corrects: mo-312770
import Mathlib

/-!
# Remainder term in an integral linked to the Riemann zeta function

Source: https://mathoverflow.net/questions/312770

We keep the factor 1 − exp(−m(j+1)t) exactly as printed. The displayed
quantity itself tends to ζ(k), written as its positive Dirichlet series.
Thus no c(m) > 1 gives even a geometric upper bound for this quantity.
The error obtained by subtracting it from ζ(k) is a different sequence.
-/

namespace OMA.S_mo_312770_c2

open Filter Topology MeasureTheory

noncomputable def expression (m k N : ℕ) : ℝ :=
  (1 / ((k - 1).factorial * (N.factorial : ℝ))) *
    ∑ j ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ (N - j) * N.choose j * ((j : ℝ) + 1) ^ N *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) / (Real.exp t - 1) *
          (1 - Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t)))

theorem main : ∀ m k : ℕ, 1 ≤ m → 2 ≤ k →
    Tendsto (expression m k) atTop (𝓝 (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ k)) ∧
    ∀ c : ℝ, 1 < c → ¬ Asymptotics.IsBigO atTop (expression m k) (fun N : ℕ => (1 / c) ^ N) := by
  sorry

end OMA.S_mo_312770_c2
