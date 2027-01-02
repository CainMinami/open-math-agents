-- corrects: oeis-a368749
import Mathlib

/-!
# Gaps between primes with exactly n numbers that are not prime powers (OEIS A368749)

Source: OEIS A368749, "a(n) is the smallest prime p such that there are n numbers between p and
nextprime(p) which are not prime powers", offset 0, comment: "Conjecture: the sequence is infinite
(number of nonprime powers between consecutive primes is arbitrarily large; see A014963)."

**What was wrong.** The earlier statement asked only for gaps with at least n such numbers. This is
the remark in parentheses, and it is a known theorem: there are arbitrarily long blocks of
consecutive integers without prime powers.

**What changed.** `main` asks for exactly n such numbers, for every n. This is what the sequence
needs in order to be infinite, since a(n) is defined by an exact count.

Notes.
* The entry's parenthesis reads like an explanation of "infinite", but it is weaker: it does not
  give a term a(n) for every n. The statement here follows the definition in the title of the entry,
  not the parenthesis. The companion entry A368748 (the number of such integers in the n-th prime
  gap) prints it directly: "Conjecture: Every nonnegative integer appears in this sequence (at least
  once)."
* A gap between two odd primes contains an odd number of integers. So for even n it must contain a
  proper prime power, as 13, 14, 15, 16, 17 does for n = 2.
* Checked by computer: the 47 listed values (n from 0 to 46) agree with this definition.
-/

namespace OMA.S_oeis_a368749_c2

/-- The sequence A368749 is infinite: for every `n` there are consecutive primes `p < q` with
exactly `n` numbers between them that are not prime powers. -/
theorem main :
    ∀ n : ℕ, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
      (∀ r : ℕ, p < r → r < q → ¬ r.Prime) ∧
      ((Finset.Ioo p q).filter (fun m : ℕ => ¬ IsPrimePow m)).card = n := by
  sorry

end OMA.S_oeis_a368749_c2
