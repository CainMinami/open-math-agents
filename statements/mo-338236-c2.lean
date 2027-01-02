-- corrects: mo-338236
import Mathlib

/-!
From Firoozbakht's conjecture to conjectures on sequences or series of primes, https://mathoverflow.net/questions/338236
Credit: @pankajarm
p n is the n-th prime (p 1 = 2). Conjecture 1: prod_{n<=N} (1 + p(n+1)^n / p(n)^(n+1)) = O(N log N). Conjecture 2:
sum_{n>=2} (-1)^n n p(n-1)^(-n/(n-1)) converges (as a series, not absolutely). Neither is proved or refuted here; this
partial answer shows what they amount to.
(1) Conjecture 1 implies the bound p(n+1) - p(n) = O((log p(n))^2) of Cramer's conjecture, which is open, so a proof of
Conjecture 1 would settle that bound. (2) Firoozbakht's conjecture holds iff every factor of the product is < 2.
(3) The series in Conjecture 2 does not converge absolutely, its terms tend to 0, and Conjecture 2 holds iff the
series of paired differences t(2k) - t(2k+1), k >= 1, converges, where t(n) = n p(n-1)^(-n/(n-1)).
-/

open Filter Topology Asymptotics

namespace OMA.S_mo_338236_c2

/-- The `n`-th prime for `n ≥ 1`: `p 1 = 2`, `p 2 = 3`, ... -/
noncomputable def p (n : ℕ) : ℝ := (Nat.nth Nat.Prime (n - 1) : ℕ)

/-- The factor of index `n` in the product of Conjecture 1. -/
noncomputable def factor (n : ℕ) : ℝ := 1 + p (n + 1) ^ n / p n ^ (n + 1)

def Conjecture1 : Prop :=
  (fun N : ℕ => ∏ n ∈ Finset.Icc 1 N, factor n) =O[atTop] fun N : ℕ => (N : ℝ) * Real.log N

/-- The absolute value of the term of index `n ≥ 2` in Conjecture 2. -/
noncomputable def t (n : ℕ) : ℝ := n * p (n - 1) ^ (-((n : ℝ) / ((n : ℝ) - 1)))

def Conjecture2 : Prop :=
  ∃ l : ℝ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 2 N, (-1 : ℝ) ^ n * t n) atTop (𝓝 l)

/-- `p(n+1)^(1/(n+1)) < p(n)^(1/n)` for all `n ≥ 1`. -/
def Firoozbakht : Prop :=
  ∀ n : ℕ, 1 ≤ n → p (n + 1) ^ (1 / ((n : ℝ) + 1)) < p n ^ (1 / (n : ℝ))

theorem main :
    (Conjecture1 → (fun n : ℕ => p (n + 1) - p n) =O[atTop] fun n : ℕ => Real.log (p n) ^ 2) ∧
    (Firoozbakht ↔ ∀ n : ℕ, 1 ≤ n → factor n < 2) ∧
    (¬ Summable fun n : ℕ => (-1 : ℝ) ^ (n + 2) * t (n + 2)) ∧
    Tendsto t atTop (𝓝 0) ∧
    (Conjecture2 ↔ ∃ l : ℝ,
      Tendsto (fun K : ℕ => ∑ k ∈ Finset.Icc 1 K, (t (2 * k) - t (2 * k + 1))) atTop (𝓝 l)) := by sorry

end OMA.S_mo_338236_c2
