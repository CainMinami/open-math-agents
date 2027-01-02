-- corrects: mo-259569
import Mathlib

/-!
Exact value of a constant related to the Quickhull algorithm, https://mathoverflow.net/questions/259569
Credit: @pankajarm

The question asks for the exact value of `S = ∑_{n ≥ 1} n 2^n sin(π/2^n) (1 - cos(π/2^n))`.
Partial answer: the series converges, its sum `S` equals `∑_{n ≥ 0} (π - 2^n sin(π/2^n))`, and it also equals the
alternating power series in `π` given by `∑_{k ≥ 1} (-1)^(k+1) π^(2k+1) / (2k+1)! * 4^k / (4^k - 1)`.
Moreover `4.7033 < S < 4.7034`, and `S` is strictly smaller than `3π/2`, the nearby value mentioned in the question.
Whether `S` has a closed form in elementary constants is left open.
In the formal statement the sums over `n ≥ 1` and `k ≥ 1` are indexed from `0`, with `n + 1` and `k + 1` in the terms.
-/

namespace OMA.S_mo_259569_c2

open Real

/-- The `n`-th term of the series in the question, `n 2^n sin(π/2^n) (1 - cos(π/2^n))`. -/
noncomputable def term (n : ℕ) : ℝ :=
  n * 2 ^ n * sin (π / 2 ^ n) * (1 - cos (π / 2 ^ n))

theorem main : ∃ S : ℝ,
    HasSum (fun n : ℕ => term (n + 1)) S ∧
    HasSum (fun n : ℕ => π - 2 ^ n * sin (π / 2 ^ n)) S ∧
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * (π ^ (2 * k + 3) / (Nat.factorial (2 * k + 3) : ℝ)) *
      (4 ^ (k + 1) / (4 ^ (k + 1) - 1))) S ∧
    4.7033 < S ∧ S < 4.7034 ∧ S < 3 * π / 2 := by sorry

end OMA.S_mo_259569_c2
