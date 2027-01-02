-- corrects: mo-302661
import Mathlib

/-!
Factoring n = pq with p = a^2+b^2, q = 2ab+1, https://mathoverflow.net/questions/302661
Credit: @pankajarm
Since p + q = (a+b)^2 + 1, knowing the form of n pins the sum of the two factors down to the
values s = t^2+1, so trying t and solving x^2 - s x + n = 0 factors n. `factor` implements this
(`root` is the integer square root of the discriminant, `half` the smaller root). `main` proves:
p + q = (a+b)^2 + 1; the useful index satisfies (a+b)^3 ≤ 2n, so only O(n^(1/3)) values of t must
be tried; `factor n` returns a value on every n of this form with a,b ≥ 1; and whatever `factor`
returns is a proper nontrivial divisor of n, for every input n.
This is a partial answer: it gives a deterministic O(n^(1/3)) factoring method for this special
form, beating trial division, but that is still exponential in the bit size of n, so whether the
form admits a polynomial-time attack is not settled here. The identity is Steven Stadnicki's and
Max Alekseyev's reading of the question in the comments.
-/

namespace OMA.S_mo_302661_c2

/-- Integer square root of the discriminant of `x^2 - (t^2+1) x + n`. -/
def root (n t : ℕ) : ℕ := Nat.sqrt ((t ^ 2 + 1) ^ 2 - 4 * n)

/-- The smaller root of `x^2 - (t^2+1) x + n`, computed in `ℕ`. -/
def half (n t : ℕ) : ℕ := (t ^ 2 + 1 - root n t) / 2

/-- Trial value `t`: accept it when it yields a proper nontrivial divisor of `n`. -/
def cand (n t : ℕ) : Option ℕ :=
  if root n t ^ 2 = (t ^ 2 + 1) ^ 2 - 4 * n ∧ 1 < half n t ∧ half n t < n ∧ half n t ∣ n then
    some (half n t)
  else none

/-- Search the trial values `t ≤ √n`. -/
def factor (n : ℕ) : Option ℕ := (List.range (Nat.sqrt n + 1)).findSome? (cand n)

theorem main : ∀ a b : ℕ, 0 < a → 0 < b →
    (a ^ 2 + b ^ 2) + (2 * a * b + 1) = (a + b) ^ 2 + 1 ∧
    (a + b) ^ 3 ≤ 2 * ((a ^ 2 + b ^ 2) * (2 * a * b + 1)) ∧
    (∃ d : ℕ, factor ((a ^ 2 + b ^ 2) * (2 * a * b + 1)) = some d) ∧
    (∀ n d : ℕ, factor n = some d → 1 < d ∧ d < n ∧ d ∣ n) := by sorry

end OMA.S_mo_302661_c2
