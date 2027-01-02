-- corrects: oeis-a377118
import Mathlib

/-!
# A377118: primes dividing the coefficient of 2^(1/3) in (2^(1/3) + 2^(2/3))^n

Source: https://oeis.org/A377118 (OEIS Foundation, CC BY-SA 4.0), conjecture by Clark Kimberling
(Oct 26 2024).

OEIS name, offset 0: a(n) = coefficient of 2^(1/3) in the expansion of (2^(1/3) + 2^(2/3))^n.
Data: 0, 1, 2, 6, 18, 48, 144, 396, 1152, 3240, ... (b-file A377118, n = 0..29).

Comment (Clark Kimberling): Conjecture: every prime divides a(n) for infinitely many n, and if
K(p) = (k(1), k(2), ...) is the maximal subsequence of indices n such that p divides a(n), then
the difference sequence of K(p) is eventually periodic; indeed, K(p) is purely periodic for the
first 6 primes, with respective period lengths 1, 5, 4, 17, 1, 13 and these periods:
p = 2: (1); p = 3: (9, 4, 1, 2, 8); p = 5: (7, 6, 5, 22);
p = 7: (60, 23, 5, 9, 16, 8, 42, 7, 19, 1, 2, 10, 31, 4, 11, 6, 34); p = 11: (30);
p = 13: (119, 13, 9, 25, 15, 51, 45, 1, 2, 17, 41, 28, 54).

The earlier statement `oeis-a377118` also transcribed the "indeed" data clause with its printed
prime labels and with index 0 included, and its disproof refuted only that clause (K(2) starts
0, 2, 3, ... because a(0) = 0 and a(1) = 1); the review note on it (content/open_review.json,
PR 9271) judged this a boundary effect and a garbled table, not the substantive conjecture.

Formalization notes.
* Write t = 2^(1/3). Since X^3 - 2 is irreducible over Q, the numbers 1, t, t^2 are linearly
  independent over Q, so the coefficient of t is well defined. Multiplying A + B*t + C*t^2 by
  t + t^2 and using t^3 = 2 gives (2B + 2C) + (A + 2C)*t + (A + B)*t^2. So the coefficient
  vectors of (t + t^2)^n in the basis 1, t, t^2 are the iterates of `step` from (1, 0, 0), and
  `a n` is the t coordinate. This reproduces the OEIS data and b-file (n = 0..29).
* `main` states the general part of the conjecture, for every prime p: the set K(p) of indices
  n with p | a n is infinite, and the difference sequence of K(p) is eventually periodic.
  Since K(p) is infinite, eventual periodicity of its difference sequence is equivalent to
  eventual periodicity of the indicator of K(p), which is how it is stated: there are N and
  T > 0 with p | a (n + T) iff p | a n for all n >= N. K(p) includes n = 0, as a 0 = 0; this
  does not affect eventual periodicity.
* The "indeed" data clause is not restated, because it is false as printed: a(0) = 0,
  a(1) = 1, a(2) = 2, and (t + t^2)^3 = 6 + 6t + 6t^2 makes 6 | a(n) for every n >= 3, so
  K(2) = {0, 2, 3, 4, ...} (gaps 2, 1, 1, ...) and K(3) = {0, 3, 4, 5, ...} (gaps 3, 1, 1, ...)
  are not purely periodic, and the block (9, 4, 1, 2, 8) printed for p = 3 is not the gap
  period of K(3). The six printed blocks are exactly the eventual gap periods of K(p) for
  p = 2 (or 3), 5, 11, 17, 31, 41 (computed from the recurrence), so the table is mislabelled.
  The review of the earlier statement says the general claim is true and is the substantive
  part; this is the same reading as the accepted statements for the sibling entries A377114
  and A377116 (same comment wording): only the general part is formalized.
Prior work: the conjecture is Clark Kimberling's (OEIS A377118). The statement form and the
`step` pattern follow @trnorga's statements oeis-a377114 and oeis-a377116 on main; the review
note on the earlier statement (PR 9271, content/open_review.json) says the general claim is
easy and true (the sequence mod p is periodic and contains a(0) = 0), without a written proof.
No published proof for A377118 found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_oeis_a377118_c2

/-- Multiplication by `t + t^2`, where `t = 2^(1/3)`, on coefficient vectors in the basis
`1, t, t^2` (using `t^3 = 2`). -/
def step (v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (2 * v.2.1 + 2 * v.2.2, v.1 + 2 * v.2.2, v.1 + v.2.1)

/-- Coefficient vector of `(2^(1/3) + 2^(2/3))^n` in the basis `1, 2^(1/3), 2^(2/3)`. -/
def coords (n : ℕ) : ℕ × ℕ × ℕ := step^[n] (1, 0, 0)

/-- A377118: the coefficient of `2^(1/3)` in `(2^(1/3) + 2^(2/3))^n`. -/
def a (n : ℕ) : ℕ := (coords n).2.1

/-- Clark Kimberling's conjecture (general part): for every prime `p` the indices `n` with
`p ∣ a n` form an infinite set whose difference sequence is eventually periodic, stated as
eventual periodicity of its indicator. -/
theorem main : ∀ p : ℕ, p.Prime →
    {n : ℕ | p ∣ a n}.Infinite ∧
      ∃ N T : ℕ, 0 < T ∧ ∀ n : ℕ, N ≤ n → (p ∣ a (n + T) ↔ p ∣ a n) := by
  sorry

end OMA.S_oeis_a377118_c2
