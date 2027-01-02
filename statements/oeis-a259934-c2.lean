-- corrects: oeis-a259934
import Mathlib

/-!
# A175304 (the question behind A259934): no squares, and closure under doubling odd members

Source: https://oeis.org/A259934 and https://oeis.org/A175304
Credit: @pankajarm

The site asks whether there are infinitely many positive m with d(m + d(m)) = d(m), where d is
the number of divisors (these m form A175304; Vladimir Shevelev conjectured infinitely many).

What is proved. This is a background result on the set A175304; it does not settle the question
(infinitely many or finitely many such m is not covered). `main` proves two facts stated in the
comments of A175304:
(1) no positive square is in A175304: d(k^2 + d(k^2)) ≠ d(k^2) for every k ≥ 1
    (Vladimir Shevelev, Feb 10 2017: d(k^2) is odd and at most 2k - 1, so k^2 + d(k^2) lies strictly
    between k^2 and (k+1)^2, is not a square, and has an even number of divisors);
(2) if k is odd and in A175304, then 2k is in A175304 (Charlie Neder, Jan 14 2019). The proof uses
    (1): such k is not a square, so d(k) is even, k + d(k) is odd, and d(2x) = 2 d(x) for odd x.
The positivity in (1) is needed: m = 0 satisfies the equation, since d(0) = 0 here.

Objects. `d` is copied word for word from the earlier edition oeis-a259934.

Earlier edition. oeis-a259934 on upstream main proves Shevelev's Jul 21 2015 remark (three terms of
A259934 in arithmetic progression give a member of A175304); review issue 114200 (machinelearning-guy)
flags it as the entry's own one-line implication. This edition keeps `d` and states only (1) and (2).

Earlier work. The arguments are Shevelev's and Neder's comments in A175304, formalized here; no earlier
Lean proof of (1) or (2) was found (no chalu72 branch or PythonProgrammer77 note for A259934 or A175304).
-/

namespace OMA.S_oeis_a259934_c2

/-- `d n` is the number of divisors of `n` (A000005). -/
def d (n : ℕ) : ℕ := (Nat.divisors n).card

theorem main :
    (∀ k : ℕ, 1 ≤ k → d (k ^ 2 + d (k ^ 2)) ≠ d (k ^ 2)) ∧
    (∀ k : ℕ, Odd k → d (k + d k) = d k → d (2 * k + d (2 * k)) = d (2 * k)) := by
  sorry

end OMA.S_oeis_a259934_c2
