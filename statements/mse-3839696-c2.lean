-- corrects: mse-3839696
import Mathlib

/-!
Orges Leka, https://math.stackexchange.com/questions/3839696
The diagonal positivity question for the van der Pol quartic.

The linked Sage cell uses range(1,100) for k and n = 2*k+1, hence checks
only 3 through 199 (odd). It tests pol4(n,n), recomputing all three
coefficients at n. The universal conjecture below retains that dependence
and extends beyond the experiment. No perfection assumption is made.
-/

namespace OMA.S_mse_3839696_c2

/-- Sum divisor pairs (d, n/d) starting at d, counting a square root once. -/
def pairs (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, d =>
    if d * d > n then 0 else
      (if n % d = 0 then d + (if d * d = n then 0 else n / d) else 0) +
        pairs n fuel (d + 1)

/-- Sum of positive divisors. Starting at one, n steps cover all d² ≤ n. -/
def sigma (n : ℕ) : ℕ := pairs n n 1

/-- Partial convolution over 1 ≤ k ≤ r with weight k^i. -/
def moment (n i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => moment n i k + (k + 1)^i * sigma (k + 1) * sigma (n - (k + 1))

def a (n i : ℕ) : ℤ := moment n i ((n - 1) / 2)

def f (n : ℕ) (x : ℤ) : ℤ :=
  x^4 - x^3 + 12 * a n 0 * x^2 - 60 * a n 1 * x + 60 * a n 2

theorem main : ∀ m : ℕ, Odd m → 1 < m → 0 < f m m := by sorry

end OMA.S_mse_3839696_c2
