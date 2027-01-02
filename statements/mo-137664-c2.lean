-- corrects: mo-137664
import Mathlib

/-!
Can the series `∑ q^(F_n)` be expressed in terms of theta functions?, https://mathoverflow.net/questions/137664
Credit: @pankajarm
For complex `q`, with `F_n = Nat.fib n` and `F_(-n) = (-1)^(n+1) F_n`, it is proved that: (1) `∑_{n ≥ 0} q^(F_n)` converges
absolutely for `|q| < 1`; (2) it diverges for `|q| ≥ 1`, so its radius of convergence is 1; (3) for every `q ≠ 0`, the
two halves `∑_{n ≥ 0} q^(F_n)` and `∑_{n ≥ 0} q^(F_(-n))` of the two-sided series are never both summable, which is the
asker's remark that the two-sided sum diverges everywhere.
Background result: no closed form or functional equation is given; whether one exists is not covered.
-/

namespace OMA.S_mo_137664_c2

/-- The Fibonacci number with negative index, `F_(-n) = (-1)^(n+1) F_n`. -/
def negFib (n : ℕ) : ℤ := (-1) ^ (n + 1) * (Nat.fib n : ℤ)

theorem main : ∀ q : ℂ,
    (‖q‖ < 1 → Summable fun n : ℕ => ‖q ^ Nat.fib n‖) ∧
    (1 ≤ ‖q‖ → ¬ Summable fun n : ℕ => q ^ Nat.fib n) ∧
    (q ≠ 0 → ¬ (Summable (fun n : ℕ => q ^ Nat.fib n) ∧ Summable (fun n : ℕ => q ^ negFib n))) := by sorry

end OMA.S_mo_137664_c2
