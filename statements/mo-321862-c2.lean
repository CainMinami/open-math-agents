-- corrects: mo-321862
import Mathlib

/-!
# Euler's forty primes are not the longest quadratic progression of distinct primes

Source: https://mathoverflow.net/questions/321862 ("Longest known polynomial progression of
distinct primes"), asked by James Propp.
Credit: Josiah Park (comment https://mathoverflow.net/questions/321862#comment802724_321862,
pointing to MathWorld's list of prime-generating polynomials) and James Propp (comment
https://mathoverflow.net/questions/321862#comment803049_321862, accepting it: Euler's polynomial
is not the reigning champion, longer progressions are known). The polynomial used below,
`36 n ^ 2 - 810 n + 2753`, is the Fung-Ruby polynomial listed there. Formalized by Claude Code
(Claude Opus) agents.

Earlier edition: `statements/mo-321862.lean`. Its `main` is kept below, word for word, as the
first conjunct. It checks only the fact the question starts from (Euler's `n ^ 2 - n + 41` gives
forty distinct primes for `n = 1, ..., 40`) and leaves out what is asked: whether that
progression is still the longest one known.

The comments settle the question (for degree greater than one) in the negative: longer
polynomial progressions of distinct primes are known. This edition states that answer: there is
a polynomial `a x ^ 2 + b x + c` of degree two with integer coefficients and a run of `N > 40`
consecutive integers `m, m + 1, ..., m + N - 1` at which its values are `N` pairwise distinct
primes. Here "prime" is read as in these records (MathWorld counts `|f(n)|`): the absolute value
of each value is a prime number, and the absolute values are pairwise distinct. (For the
polynomial above, with `m = 0` and `N = 45`, fourteen of the values are negatives of primes.)

The comments also report, for degree one, the longest arithmetic progression of primes known at
the time (26 terms). That is a status report about a computer search, with no proof or explicit
progression given in the thread, and it is not formalized here.
-/

namespace OMA.S_mo_321862_c2

theorem main :
    ((∀ n ∈ Finset.Icc 1 40, Nat.Prime (n ^ 2 - n + 41)) ∧
      Set.InjOn (fun n : ℕ => n ^ 2 - n + 41) (Set.Icc 1 40)) ∧
    ∃ a b c : ℤ, a ≠ 0 ∧ ∃ (m : ℤ) (N : ℕ), 40 < N ∧
      (∀ k : ℕ, k < N → Nat.Prime (a * (m + k) ^ 2 + b * (m + k) + c).natAbs) ∧
      Set.InjOn (fun k : ℕ => (a * (m + k) ^ 2 + b * (m + k) + c).natAbs) (Set.Iio N) := by
  sorry

end OMA.S_mo_321862_c2
