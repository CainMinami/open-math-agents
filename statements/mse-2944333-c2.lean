-- corrects: mse-2944333
import Mathlib

/-!
Dividing a polynomial by a polynomial of higher degree, https://math.stackexchange.com/questions/2944333
Credit: @pankajarm

For exponents `e₁, …, e_k ≥ 1` with partial sums `s_n = e₁ + … + e_n` (`s_0 = 0`) the question sets
`x_k = (∑_{i=1}^k 2^{s_{i-1}} 3^{k-i}) / (2^{s_k} - 3^k)` and asks why `1` is the only natural number it can be.
Here `e` is a sequence indexed from `0` (so `e 0 = e₁`) and `x k e` is that rational number.
`main` proves: (1) for every `k ≥ 1`, all exponents equal to `2` give `x_k = 1` (as in the question and in the
parent statement by @Genbox); (2) for `k = 1, 2, 3`, if `x_k` is a positive integer `m`, then `m = 1` and all
exponents equal `2`. This is a partial answer: the claim for `k ≥ 4` (which is tied to the Collatz cycle
problem, as the commenter HOWAREWEHERE notes) is not covered. We did not check whether the cases `k ≤ 3` are in
the literature; the parent only computed the two constant-exponent cases.
-/

namespace OMA.S_mse_2944333_c2

/-- `s e n = e 0 + … + e (n-1)`. -/
def s (e : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, e i

/-- The quotient `x_k` of the question for the exponents `e 0, …, e (k-1)`. -/
def x (k : ℕ) (e : ℕ → ℕ) : ℚ :=
  (∑ i ∈ Finset.range k, (2 : ℚ) ^ (s e i) * 3 ^ (k - 1 - i)) / ((2 : ℚ) ^ (s e k) - 3 ^ k)

theorem main :
    (∀ k : ℕ, 0 < k → x k (fun _ => 2) = 1) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ e : ℕ → ℕ, (∀ i < k, 1 ≤ e i) →
      ∀ m : ℕ, 0 < m → x k e = m → m = 1 ∧ ∀ i < k, e i = 2) := by sorry

end OMA.S_mse_2944333_c2
