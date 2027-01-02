-- corrects: oeis-a063520
import Mathlib

/-!
# A063520: Sum divides product: number of solutions of rst = n(r+s+t)

Source: https://oeis.org/A063520
Credit: @pankajarm

## The entry
Name: Sum divides product: number of solutions (r,s,t), r>=s>=t>0, to the equation rst = n(r+s+t).
Offset 1; data 1, 3, 6, 5, 8, 8, 8, 14, 13, 9, 14, 17, ...
Comment (David W. Wilson): Conjecturally, includes all positive integers except 2, 4, 7 and 11.

## What is stated
This is a PARTIAL result on Wilson's conjecture: three of the four exceptions are real, that is, 2, 4 and 7 are never
values of the sequence. `a n` is the number of triples `(r, s, t)` with `r >= s >= t > 0` and `r s t = n (r + s + t)`.
The theorem says:
1. `a 1, ..., a 12` are the first 12 terms of the entry;
2. `a n >= 8` for every `n >= 5` (equality holds for n = 5, as clause 1 shows);
3. for every `n >= 1`, `a n` is none of 2, 4, 7.

Not covered: that 11 is never a value, and that all other positive integers are values. These two parts of the conjecture
stay open here.

## How it is settled
For a fixed `t` the equation is `(tr - n)(ts - n) = n (n + t^2)`, so every factorisation of `n (n + t^2)` into two factors
congruent to `-n` modulo `t` gives a solution. For `n >= 5` eight solutions can be written down explicitly: with `t` in
{1, 2, 4} if `n` is twice an odd number, with `t` in {1, 2, 3} if `n` is 1 modulo 12, and with `t` in {1, 2} in all other
cases (4 divides `n`; `n` is odd and is 3 modulo 4, or 0 or 2 modulo 3). A few small `n` are checked by computation, and
clause 3 follows from clause 2 and the values 1, 3, 6, 5 for `n = 1, 2, 3, 4`.

## Earlier work
The parent oeis-a063520 reads the comment as a claim about which `n` have a solution at all, and was disproved by the
solution (8, 3, 1) for n = 2. Wilson's remark is about the values of the sequence. This was noted in the review of the disproof
(pull request 14079) and reported by Ezio99 in review issue 301862; a statement of the full conjecture in the right reading was
proposed by connoranderson in pull request 14240. The factorisation for fixed `t` is standard.
-/

namespace OMA.S_oeis_a063520_c2

/-- The solutions `(r, s, t)` of `r s t = n (r + s + t)` with `r ≥ s ≥ t > 0`. -/
def solutions (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {p | 0 < p.2.2 ∧ p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.1 * p.2.1 * p.2.2 = n * (p.1 + p.2.1 + p.2.2)}

/-- A063520, for `n ≥ 1`: the number of solutions. -/
noncomputable def a (n : ℕ) : ℕ := (solutions n).ncard

/-- The sequence is at least 8 from `n = 5` on, and never takes the values 2, 4 and 7. -/
theorem main :
    (List.range 12).map (fun i => a (i + 1)) = [1, 3, 6, 5, 8, 8, 8, 14, 13, 9, 14, 17] ∧
    (∀ n : ℕ, 5 ≤ n → 8 ≤ a n) ∧
    (∀ n : ℕ, 1 ≤ n → a n ≠ 2 ∧ a n ≠ 4 ∧ a n ≠ 7) := by
  sorry

end OMA.S_oeis_a063520_c2
