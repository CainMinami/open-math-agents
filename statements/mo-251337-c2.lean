-- corrects: mo-251337
import Mathlib

/-!
Paneitz-Branson operator and Q-curvature, https://mathoverflow.net/questions/251337
Credit: @pankajarm
Background result: the `P_g` side of the question's formula computed in one model case, the flat metric on ℝⁿ,
n ≥ 3, n ≠ 4 (where `P_g = Δ²`), with `u = (1 + |x|²)^(-(n-4)/2)`. `main` proves, with the radial Laplacian
`Δf = f'' + (n-1)/r f'` taken as definition and `r > 0`, that `Δ²u = n(n-4)(n²-4)(1 + r²)^(-(n+4)/2)`.
Hence `2/(n-4) u^(-(n+4)/(n-4)) P_g u = 2n(n²-4)`, which agrees with the known Q-curvature of `h = u^(4/(n-4)) g`,
the round sphere of radius 1/2; this last comparison, and Q-curvature itself, are not formalized.
The general formula and its proof (Paul's comment points to Branson's paper) are not covered.
-/

namespace OMA.S_mo_251337_c2

/-- The radial Laplacian in dimension `n`: `f'' + (n-1)/r f'`. -/
noncomputable def radLap (n : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + (n - 1) / r * deriv f r

theorem main : ∀ n : ℕ, 3 ≤ n → n ≠ 4 → ∀ r : ℝ, 0 < r →
    radLap n (radLap n (fun s => (1 + s ^ 2) ^ (-(((n : ℝ) - 4) / 2)))) r =
      n * ((n : ℝ) - 4) * ((n : ℝ) ^ 2 - 4) * (1 + r ^ 2) ^ (-(((n : ℝ) + 4) / 2)) := by
  sorry

end OMA.S_mo_251337_c2
