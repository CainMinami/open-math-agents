-- corrects: mo-376778
import Mathlib

/-!
Consecutive integers which are products of Fibonacci numbers, https://mathoverflow.net/questions/376778
Credit: @pankajarm
Partial answer, for runs of k consecutive integers in the set `M` of products of Fibonacci numbers F_i, i ≥ 1.
For k ≥ 14 there are none: an element of `M` divisible by 7 is divisible by 21 (idea from Ilya Bogdanov's comment), and
14 consecutive integers contain two multiples of 7 that differ by 7. For k = 3 there are infinitely many, as the question
says. `main` also checks the runs 1, ..., 6 and 24, ..., 27 and that 7 is not in `M`. Whether there are infinitely many
runs for 4 ≤ k ≤ 13 stays open here.
-/

namespace OMA.S_mo_376778_c2

/-- The products of Fibonacci numbers `F_i` with `i ≥ 1` (repetitions allowed; the empty product is `1`). -/
def M : Set ℕ := {m | ∃ s : Multiset ℕ, (∀ i ∈ s, 1 ≤ i) ∧ m = (s.map Nat.fib).prod}

/-- The `k` consecutive integers `n, n + 1, ..., n + k - 1` all lie in `M`. -/
def Run (k n : ℕ) : Prop := ∀ i < k, n + i ∈ M

theorem main :
    (∀ m ∈ M, 7 ∣ m → 21 ∣ m) ∧
    (∀ k, 14 ≤ k → ∀ n, ¬ Run k n) ∧
    {n | Run 3 n}.Infinite ∧
    Run 6 1 ∧ Run 4 24 ∧ 7 ∉ M := by sorry

end OMA.S_mo_376778_c2
