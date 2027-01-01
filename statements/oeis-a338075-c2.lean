-- corrects: oeis-a338075
import Mathlib

/-!
# Robert Israel's two conjectures for https://oeis.org/A338075

Coefficient extraction is by formal division. Multiplying B by 1-x-y-z
gives the constant 1, so each coefficient is the sum of its three
predecessors plus the constant term contribution. Missing indices give zero.
The numerator 1+xyz then adds a simultaneous shift of all three indices.

We use the hypergeometric definition of the Legendre function regular at 1
(DLMF 14.3.1, order zero), as a formal series in X.
-/

namespace OMA.S_oeis_a338075_c2

open PowerSeries

/-- Coefficient of x^i y^j z^k in 1/(1-x-y-z). -/
def b (i j k : ℕ) : ℕ :=
  (if i + j + k = 0 then 1 else 0) +
  (if i = 0 then 0 else b (i-1) j k) +
  (if j = 0 then 0 else b i (j-1) k) +
  (if k = 0 then 0 else b i j (k-1))
termination_by i + j + k
decreasing_by all_goals omega

/-- Diagonal of (1+xyz)/(1-x-y-z). -/
def a (n : ℕ) : ℚ :=
  (b n n n : ℚ) + if n = 0 then 0 else (b (n-1) (n-1) (n-1) : ℚ)

/-- P_ν(1-sX) = ₂F₁(-ν,ν+1;1;sX/2), with rising factorials expanded. -/
def legendre (ν s : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∏ r ∈ Finset.range n, ((-ν + r) * (ν + 1 + r) * (s / 2) / ((r : ℚ) + 1)^2)

theorem main :
    (PowerSeries.mk a = (1 + X) * legendre (-1/3) 54) ∧
    (∀ n : ℕ, (-27 * (n : ℚ) ^ 2 - 27 * (n : ℚ) - 6) * a (n + 1) +
      (-53 * (n : ℚ) ^ 2 - 214 * (n : ℚ) - 173) * a (n + 2) +
      (-25 * (n : ℚ) ^ 2 - 179 * (n : ℚ) - 319) * a (n + 3) +
      ((n : ℚ) ^ 2 + 8 * (n : ℚ) + 16) * a (n + 4) = 0) := by
  sorry

end OMA.S_oeis_a338075_c2
