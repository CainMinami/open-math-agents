-- corrects: mse-2347403
import Mathlib

/-!
https://math.stackexchange.com/questions/2347403

Use the quantitative twin prime conjecture in its inverse counting form:
the n-th lesser twin prime is asymptotic to c n (log n)^2 for some c > 0.
For every ε > 0 take h(n) = n and g(n) = (1/2 + ε)n.
Here n = k + 1 because the enumeration starts at index zero.
-/

open Filter

namespace OMA.S_mse_2347403_c2

theorem main :
    ∀ q : ℕ → ℕ, StrictMono q →
      (∀ p : ℕ, (p.Prime ∧ (p + 2).Prime) ↔ p ∈ Set.range q) →
      (∃ c : ℝ, 0 < c ∧ Tendsto
        (fun i : ℕ => (q i : ℝ) / (((i : ℝ) + 1) * Real.log ((i : ℝ) + 1) ^ 2))
        atTop (nhds c)) →
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K < q k →
        (∑ i ∈ (Finset.range k).filter (fun i => q i + 2 ≤ q k), (q i : ℝ)) ≤
          (1 / 2 + ε) * ((k : ℝ) + 1) * q k := by sorry

end OMA.S_mse_2347403_c2
