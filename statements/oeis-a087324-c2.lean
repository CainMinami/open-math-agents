-- corrects: oeis-a087324
import Mathlib

/-!
# OEIS A087324: numbers with the same prime signature as their 9's complement
Source: https://oeis.org/A087324, conjectures by Amarnath Murthy (Sep 04 2003) in his entry;
the data were corrected and extended by David Wasserman (May 06 2005).

A087324 lists the numbers `n` such that `n` and its 9's complement have the same prime
signature (for example 34 = 2·17 and 99 - 34 = 65 = 5·13). The entry states two conjectures:
(1) the sequence is infinite; (2) for every prime signature there corresponds a term of the
sequence, i.e. a term with that signature.

The earlier statement oeis-a087324 let conjecture (2) range over all finite multisets of
positive integers, the empty one included; only `1` has the empty signature and its complement
`8` does not, so that version fails for a trivial reason the conjecture plainly does not mean
(community review of PR 14434).

How `main` matches the question. The objects are those of the earlier statement, unchanged:
* `comp9 n = 10^d - 1 - n` where `d` is the number of decimal digits of `n`; this is the number
  obtained by replacing every digit `c` of `n` by `9 - c`.
* `sig m` is the prime signature of `m`: the multiset of the exponents in the factorisation of
  `m` (a multiset, so the order of the exponents does not matter).
* `P n` says `n` is a term: `n ≥ 1`, `comp9 n ≥ 1` and `sig n = sig (comp9 n)`. The condition
  `comp9 n ≥ 1` only removes `n = 9, 99, 999, …`, whose complement `0` has no prime signature.
`main` is the conjunction of the answers to the two conjectures.
* Part (1), the first conjunct: the set of terms is infinite. Conjecture (1) is true.
* Part (2), the second conjunct: the negation of conjecture (2) for prime signatures of integers
  `> 1`. These are exactly the nonempty finite multisets of positive integers (the multiset
  `{e₁, …, e_k}` is the signature of `2^e₁ · 3^e₂ ⋯ p_k^e_k`), which is how `s` ranges. So
  conjecture (2) is false, and not because of the degenerate signature of `1`: no term has the
  signature `{2}` of the prime squares. In fact no term has a signature with all exponents even,
  since `n` and `comp9 n` would then both be squares, and a sum of two positive squares is never
  `10^d - 1` (it is `≡ 3 (mod 4)` for `d ≥ 2`, and `9` for `d = 1`).
Writing the answer as "(1) and not (2)" records that (1) holds; the conjunction of the two
conjectures as stated is false.

Prior work: Amarnath Murthy (the conjectures) and David Wasserman (the data). The community
review of PR 14434 noted that infinitude and the nonempty signatures were still open. On the
sister entry A087325 (10's complement, same author), Robert Israel remarked (Jul 02 2024) that
conjecture (2) fails there for the signatures `{m}` with `m` even and that `k ↦ 10k` preserves
that sequence. Those remarks concern a different sequence: the obstruction in part (2) here is
the analogous one for the 9's complement, while `k ↦ 10k` does not preserve A087324 (since
`comp9 (10k) = 10 · comp9 k + 9`), so part (1) uses the family `22…2` instead. No public proof
or refutation of either conjecture for A087324 was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_oeis_a087324_c2

/-- The prime signature of `m`: the multiset of the exponents of the primes dividing `m`. -/
noncomputable def sig (m : ℕ) : Multiset ℕ := m.primeFactors.val.map m.factorization

/-- The 9's complement of `n`: `10^d - 1 - n`, where `d` is the number of decimal digits of
`n`. -/
def comp9 (n : ℕ) : ℕ := 10 ^ (Nat.digits 10 n).length - 1 - n

/-- `n` is a term of A087324: `n ≥ 1`, its 9's complement is `≥ 1`, and both have the same
prime signature. -/
def P (n : ℕ) : Prop := 1 ≤ n ∧ 1 ≤ comp9 n ∧ sig n = sig (comp9 n)

/-- Murthy's conjectures on A087324, answered: (1) there are infinitely many terms (true), and
(2) it is false that every prime signature of an integer `> 1`, i.e. every nonempty finite
multiset of positive integers, is the signature of some term. -/
theorem main :
    {n : ℕ | P n}.Infinite ∧
      ¬ ∀ s : Multiset ℕ, s ≠ 0 → (∀ e ∈ s, 1 ≤ e) → ∃ n : ℕ, P n ∧ sig n = s := by
  sorry

end OMA.S_oeis_a087324_c2
