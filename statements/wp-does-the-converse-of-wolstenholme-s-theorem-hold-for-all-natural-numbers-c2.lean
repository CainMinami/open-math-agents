-- corrects: wp-does-the-converse-of-wolstenholme-s-theorem-hold-for-all-natural-numbers
import Mathlib

/-!
# The converse of Wolstenholme's theorem

Source: Wikipedia, List of unsolved problems in mathematics: "Does the converse of Wolstenholme's
theorem hold for all natural numbers?" The article "Wolstenholme's theorem", section "The converse
as a conjecture", gives the precise form: it is conjectured that if C(2n-1, n-1) ≡ 1 (mod n^k) "when
k = 3, then n is prime".

**What was wrong.** The earlier hypothesis was that n² divides C(2n-1, n-1). This is not
Wolstenholme's congruence: no prime satisfies it, and n = 924 refuted the statement.

**What changed.** The hypothesis is the congruence of the theorem, C(2n-1, n-1) ≡ 1 (mod n³).

Notes.
* n = 1 is left out: every congruence modulo 1 holds, and 1 is not a prime.
* The theorem itself (every prime p ≥ 5 satisfies the congruence) is not part of the statement. For
  n = 2 and n = 3 the congruence does not hold, so nothing is claimed about them.
* Checked by computer here: no composite n < 2500 satisfies the congruence. R. J. McIntosh, Acta
  Arith. 71 (1995), reports none below 10^9.
* The source asks a question. `main` is the answer that is conjectured, yes.
-/

namespace OMA.S_wp_does_the_converse_of_wolstenholme_s_theorem_hold_for_all_natural_numbers_c2

/-- **Converse of Wolstenholme's theorem.** If `n > 1` and `C(2n - 1, n - 1) ≡ 1 (mod n³)`, then
`n` is a prime. -/
theorem main :
    ∀ n : ℕ, 1 < n → Nat.choose (2 * n - 1) (n - 1) ≡ 1 [MOD n ^ 3] → n.Prime := by
  sorry

end OMA.S_wp_does_the_converse_of_wolstenholme_s_theorem_hold_for_all_natural_numbers_c2
