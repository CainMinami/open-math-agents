-- corrects: mo-458768
import Mathlib

/-!
# Aitken acceleration of the Conway–Maxwell–Poisson normalizer

https://mathoverflow.net/questions/458768

For partial sums S_n through index n-1, apply Aitken's Δ² process to
S_n, S_{n+1}, S_{n+2}. Cancelling the common term in the differences
gives the formula below, also defined when H = 0. Compare against the
last input S_{n+2}, so the transform uses no additional series terms.
The error factor tends to zero and the gap between the two estimates
provides a computable stopping criterion.
-/

namespace OMA.S_mo_458768_c2

noncomputable def term (H β : ℝ) (k : ℕ) : ℝ :=
  (H ^ k / (k.factorial : ℝ)) ^ β

noncomputable def ratio (H β : ℝ) (k : ℕ) : ℝ :=
  (H / ((k : ℝ) + 1)) ^ β

noncomputable def partialSum (H β : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, term H β k

noncomputable def aitken (H β : ℝ) (n : ℕ) : ℝ :=
  partialSum H β n + term H β n / (1 - ratio H β n)

theorem main : ∀ H β : ℝ, 0 ≤ H → 0 < β → β < 1 →
    Summable (term H β) ∧
    Filter.Tendsto (aitken H β) Filter.atTop (nhds (∑' k, term H β k)) ∧
    (∀ n : ℕ, H < (n : ℝ) + 1 →
      let Z := ∑' k, term H β k
      0 ≤ aitken H β n - Z ∧
      aitken H β n - Z ≤ β / (((n : ℝ) + 1) * (1 - ratio H β n) ^ 2) *
        (Z - partialSum H β (n + 2))) ∧
    Filter.Tendsto (fun n : ℕ => β / (((n : ℝ) + 1) * (1 - ratio H β n) ^ 2))
      Filter.atTop (nhds 0) := by sorry

end OMA.S_mo_458768_c2
