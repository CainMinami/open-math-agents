-- corrects: oeis-a280520
import Mathlib

/-!
# Distinct integers whose reciprocals add up to the integer part of H(n) (OEIS A280520)

Source: OEIS A280520, comments, Jan 2017: "Conjecture: for n in A115515 (i.e.,
A055980(n+1)=A055980(n)+1), the sequences being enumerated by T(n,A055980(n)) must start with 1.
E.g., there is no 10-tuple (x_1,x_2,...,x_10) with 1 < x_1 < ... < x_10 and 1/x_1 + ... + 1/x_10 = 2
(=A055980(10))." Here T(n,k) is the "number of increasing sequences of n positive integers with
reciprocals adding up to k", and A055980(n) is the integer part of H(n) = 1 + 1/2 + ... + 1/n.

**What was wrong.** The earlier file included n = 3, where the sum is 1. There the claim fails for a
trivial reason: 1/2 + 1/3 + 1/6 = 1, and three distinct positive integers with reciprocal sum 1
cannot contain 1. The accepted disproof uses only this case.

**What changed.** The hypothesis n > 3 is added. This is a repair of the printed range. It leaves n
= 10, 30, 82, 226, ..., with sums 2, 3, 4, 5, ...

Notes.
* An increasing sequence of n positive integers is given by the finite set of its terms, and it
  starts with 1 exactly when 1 is in the set.
* `harmonic n` is H(n) in Mathlib, a rational number.
* Why this is not trivial: without 1 the largest possible sum is H(n+1) - 1, and for the n in
  question this is a little larger than the integer part of H(n). For n = 10 it is 2.0198...
* The condition on n also holds for n = 0, which n > 3 excludes as well; nothing is lost there.
-/

namespace OMA.S_oeis_a280520_c2

/-- **Conjecture (A280520), for `n > 3`.** If the integer part of `H(n+1)` is larger by one than
that of `H(n)`, then every set of `n` positive integers whose reciprocals add up to the integer
part of `H(n)` contains `1`. -/
theorem main :
    ∀ n : ℕ, 3 < n → ⌊harmonic (n + 1)⌋ = ⌊harmonic n⌋ + 1 →
      ∀ S : Finset ℕ, 0 ∉ S → S.card = n →
        ∑ x ∈ S, (1 : ℚ) / (x : ℚ) = (⌊harmonic n⌋ : ℚ) → 1 ∈ S := by
  sorry

end OMA.S_oeis_a280520_c2
