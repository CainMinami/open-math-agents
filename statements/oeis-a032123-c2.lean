-- corrects: oeis-a032123
import Mathlib

/-!
# A032123: reversible strings of 2n beads with n black beads, counted on the strings

Source: https://oeis.org/A032123
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A032123 (offset 0): Number of 2n-bead black-white reversible strings with n black
beads. Data 1, 1, 4, 10, 38, 126, 472, 1716, 6470, ... Formula section (in part):
  G.f.: (1/2)*((1-4*x)^(-1/2)+(1-4*x^2)^(-1/2)). - Mark van Hoeij, Oct 30 2011
  Conjecture: D-finite with recurrence n*(n-1)*a(n) -2*(n-1)*(3*n-4)*a(n-1)
  +4*(2*n^2-14*n+19)*a(n-2) +8*(n^2+5*n-19)*a(n-3) -16*(n-3)*(3*n-10)*a(n-4)
  +32*(n-4)*(2*n-9)*a(n-5)=0, n>5. - R. J. Mathar, Nov 09 2013
The recurrence was proved by Tong Niu (arXiv:2605.14213, 2026), as the entry's links record.

**What is stated.** A string of beads is a list of colors read from left to right, `true` for
black and `false` for white; a 2n-bead string with n black beads is a list of length 2n with n
entries `true`. A reversible string is a string taken up to reversal, the pair {l, reverse of l}
(one string when l is a palindrome). The lexicographic order on lists (false < true) is a linear
order, so each pair has exactly one member l with l ≤ l.reverse; a(n) counts those lists (a(0) = 1,
the empty string). The theorem has two conjuncts, about this count: van Hoeij's g.f., in the
former edition's form (for power series T and W over ℚ with T^2 = 1 - 4x, W^2 = 1 - 4x^2 and
constant terms 1, the g.f. G of the count satisfies 2 T W G = W + T, which is the g.f. multiplied
by 2 T W), and Mathar's recurrence for n >= 5 with the former edition's expanded coefficients.

**Earlier edition.** The former edition (statement by @ivillar, site PR 18370; proof by @ivillar,
PR 24150; shorter proofs by @Cameron-Lyons, PR 182099, @Ixionnyu, PR 384202, and @czm111111,
PR 379880) takes van Hoeij's g.f. as the definition of a(n) and proves Mathar's recurrence for its
coefficients. This edition keeps that conjunct and states it, with the g.f., for the number of
strings itself.

**Earlier work.** The count of strings by palindromes is classical (Burnside's lemma for
reversal). No Lean proof of the count was found (GitHub code search for A032123 and for Niu's paper
in Lean, the site's issues and pull requests for A032123, the public-repository lists); the
former edition's Lean proofs are about the g.f. New here is only the Lean proof for the strings.
-/

namespace OMA.S_oeis_a032123_c2

open PowerSeries

/-- A032123: the number of 2n-bead black-white reversible strings with `n` black beads, each
counted by its lexicographically smaller orientation. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {l : List Bool | l.length = 2 * n ∧ l.count true = n ∧ l ≤ l.reverse}

/-- Van Hoeij's g.f. and Mathar's recurrence, for the number of reversible strings. -/
theorem main :
    (∀ T W : ℚ⟦X⟧, T ^ 2 = 1 - 4 * X → coeff 0 T = 1 → W ^ 2 = 1 - 4 * X ^ 2 → coeff 0 W = 1 →
      2 * T * W * PowerSeries.mk (fun n => (a n : ℚ)) = W + T) ∧
    ∀ n : ℕ, 5 ≤ n →
      (-(n : ℚ) + (n : ℚ) ^ 2) * a n + (-8 + 14 * (n : ℚ) - 6 * (n : ℚ) ^ 2) * a (n - 1) +
        (76 - 56 * (n : ℚ) + 8 * (n : ℚ) ^ 2) * a (n - 2) +
        (-152 + 40 * (n : ℚ) + 8 * (n : ℚ) ^ 2) * a (n - 3) +
        (-480 + 304 * (n : ℚ) - 48 * (n : ℚ) ^ 2) * a (n - 4) +
        (1152 - 544 * (n : ℚ) + 64 * (n : ℚ) ^ 2) * a (n - 5) = 0 := by
  sorry

end OMA.S_oeis_a032123_c2
