-- corrects: mse-4750578
import Mathlib

/-!
For https://math.stackexchange.com/questions/4750578
The sequence b is the inverse-integral prediction. Shifting the partition
gives an upper bound on a itself, with an error controlled by the largest
step. In particular the prediction is asymptotically exact for bounded
positive forcing with divergent sum, including constant forcing.
-/
namespace OMA.S_mse_4750578_c2

open Filter

theorem main : ∀ (a f : ℕ → ℝ) (g : ℝ → ℝ),
    Monotone g → (∀ x, 0 < g x) → (∀ n : ℕ, 0 < f (n+1)) →
    (∀ n, a (n+1) = a n + f (n+1) / g (a n)) →
    ∃ b : ℕ → ℝ,
      (∀ N, (∫ x in a 0..b N, g x) = ∑ i ∈ Finset.range N, f (i+1)) ∧
      (∀ N, b N ≤ a N) ∧
      (∀ N (H : ℝ), 0 ≤ H →
        (∀ i < N, f (i+1) / g (a i) ≤ H) → a N ≤ b N + H) ∧
      ((∃ C : ℝ, ∀ i : ℕ, f (i+1) ≤ C) →
        Tendsto (fun N => ∑ i ∈ Finset.range N, f (i+1)) atTop atTop →
        Tendsto (fun N => a N / b N) atTop (nhds 1)) := by sorry

end OMA.S_mse_4750578_c2
