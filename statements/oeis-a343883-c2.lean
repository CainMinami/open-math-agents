-- corrects: oeis-a343883
import Mathlib

/-!
# The eight terms of OEIS A343883

Source: OEIS A343883, "Numbers k such that A023896(k) is a multiple of A340179(k)", comment:
"Conjecture: there are only 8 terms." The entry lists 3, 4, 6, 8, 10, 16, 30, 54.

**What was wrong.** In the earlier statement the parentheses were missing in `1 ≤ k → P ↔ Q`, which
Lean reads as `(1 ≤ k → P) ↔ Q`. At k = 0 the left side is then true and the right side false, so
the statement was refuted there.

**What changed.** The equivalence is now in parentheses, so that it is asked only for k ≥ 1. The
definitions are the same.

Notes.
* A023896(k) is the sum of the totatives of k, the numbers in 1, ..., k coprime to k. A340179(k) is
  the sum of A023896(k) mod x over the totatives x of k.
* For k = 1 and k = 2 the only totative is 1, so A340179(k) = 0. The number 0 divides only 0, in
  Lean as in the usual convention, so these two are not terms. This agrees with the entry.
* Checked by computer for every k up to 6000: exactly the eight listed numbers.
-/

namespace OMA.S_oeis_a343883_c2

/-- The totatives of `n`: the numbers from `1` to `n` coprime to `n`. -/
def totatives (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n)

/-- A023896: the sum of the totatives of `n`. -/
def totativeSum (n : ℕ) : ℕ :=
  ∑ x ∈ totatives n, x

/-- A340179: the sum of `totativeSum n mod x` over the totatives `x` of `n`. -/
def remainderSum (n : ℕ) : ℕ :=
  ∑ x ∈ totatives n, totativeSum n % x

/-- The conjecture of OEIS A343883: the eight listed terms are the only ones. -/
theorem main :
    ∀ k : ℕ, 1 ≤ k →
      (remainderSum k ∣ totativeSum k ↔
        k ∈ ({3, 4, 6, 8, 10, 16, 30, 54} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a343883_c2
