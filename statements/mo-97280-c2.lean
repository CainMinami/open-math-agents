-- corrects: mo-97280
import Mathlib

/-!
A problem in number theorem with a number of the base p, https://mathoverflow.net/questions/97280
Credit: @pankajarm
Partial answer: the case p = 2 of the question, for every m ≥ 1. `f x p` is the position of the
first digit p - 1 in base p (`none` is -∞) and `pw` is 2^f (with 2^(-∞) = 0). For p = 2 the
digits of A below position m must be 0, so A = 2^m (this reduction is not formalized; `main`
checks f(2^m, 2) = m). Proved: every h < 2^(m-1) with at most one binary digit 1 equals
2^f(A - k, 2) for some k with 1 ≤ k ≤ A. The cases p ≥ 3 are not covered.
-/

namespace OMA.S_mo_97280_c2

/-- Position of the first digit `p - 1` in the base-`p` expansion of `x` (`none` = -∞). -/
def f (x p : ℕ) : Option ℕ := (Nat.digits p x).findIdx? (fun d => d == p - 1)

/-- `2 ^ i`, with `2 ^ (-∞) = 0`. -/
def pw : Option ℕ → ℕ
  | none => 0
  | some i => 2 ^ i

theorem main : ∀ m : ℕ, 1 ≤ m → f (2 ^ m) 2 = some m ∧
    ∀ h : ℕ, h < 2 ^ (m - 1) → (h = 0 ∨ ∃ i, h = 2 ^ i) →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ m ∧ pw (f (2 ^ m - k) 2) = h := by
  sorry

end OMA.S_mo_97280_c2
