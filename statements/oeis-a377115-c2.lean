-- corrects: oeis-a377115
import Mathlib

/-!
# A377115: primes dividing the coefficient of sqrt(3) in (3 + sqrt(2) + sqrt(3))^n

Source: https://oeis.org/A377115 (OEIS Foundation, CC BY-SA 4.0), conjecture by Clark Kimberling
(Oct 21 2024).

OEIS name, offset 0: a(n) = coefficient of sqrt(3) in the expansion of
(3 + sqrt(2) + sqrt(3))^n.
Data: 0, 1, 6, 36, 216, 1304, 7920, 48320, 295680, 1812672, ... (b-file A377115, n = 0..23).

Comment (Clark Kimberling): Conjecture: every prime divides a(n) for infinitely many n, and if
K(p) = (k(1), k(2), ...) is the maximal subsequence of indices n such that p divides a(n), then
the difference sequence of K(p) is eventually periodic; indeed, K(p) is purely periodic for the
first 4 primes, with respective period lengths 4, 8, 10, 10 and these periods:
p = 2: (2, 1, 1, 2); p = 3: (6, 1, 1, 3, 1, 4, 2, 6); p = 5: (6, 2, 7, 3, 10, 2, 12, 3, 9, 6);
p = 7: (14, 4, 4, 2, 12, 1, 11, 5, 1, 18).

The earlier statement `oeis-a377115` also transcribed the "indeed" data clause with its printed
prime labels, and its disproof refuted only that clause (the first gap of K(7) is 8, as
7 | a(0) = 0 and 7 | a(8) = 295680); the review of PR 23038 judged this a labelling slip.

Formalization notes.
* 1, sqrt(2), sqrt(3), sqrt(6) are linearly independent over Q, and multiplying
  A + B*sqrt(2) + C*sqrt(3) + D*sqrt(6) by 3 + sqrt(2) + sqrt(3) gives
  (3A + 2B + 3C) + (A + 3B + 3D)*sqrt(2) + (A + 3C + 2D)*sqrt(3) + (B + C + 3D)*sqrt(6).
  So the coefficient vectors of (3 + sqrt(2) + sqrt(3))^n are the iterates of `step` from
  (1, 0, 0, 0), and `a n` is the sqrt(3) coordinate. This reproduces the b-file (n = 0..23).
* `main` states the general part of the conjecture, for every prime p: the set K(p) of indices
  n with p | a n is infinite, and the difference sequence of K(p) is eventually periodic.
  Since K(p) is infinite, eventual periodicity of its difference sequence is equivalent to
  eventual periodicity of the indicator of K(p), which is how it is stated: there are N and
  T > 0 with p | a (n + T) iff p | a n for all n >= N. K(p) includes n = 0, as a 0 = 0.
* The "indeed" data clause is not restated, because it is false as printed: a(n) is even for
  every n >= 2 while a(1) = 1, so K(2) = {0, 2, 3, 4, ...} has differences 2, 1, 1, 1, ...,
  which is not purely periodic and not (2, 1, 1, 2). The four printed blocks are exactly the
  gap periods of K(p) for p = 3, 5, 11, 17 (computed from the recurrence), so the prime labels
  are a slip. The review of the earlier statement calls the general part the substantive part
  of the conjecture, and this is the same reading as the accepted statements for the sibling
  entries A377114 and A377116 (same comment wording, same number 3 + sqrt(2) + sqrt(3)).
Prior work: the conjecture is Clark Kimberling's (OEIS A377115). The statement form and the
`step` map follow @trnorga's statements oeis-a377114 and oeis-a377116 on main; the review note
on the earlier statement (PR 23038, content/open_review.json) says the general part is true and
easy for a linear recurrence. No published proof for A377115 found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_oeis_a377115_c2

/-- Multiplication by `3 + sqrt 2 + sqrt 3` on coefficient vectors in the basis
`1, sqrt 2, sqrt 3, sqrt 6`. -/
def step (v : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (3 * v.1 + 2 * v.2.1 + 3 * v.2.2.1, v.1 + 3 * v.2.1 + 3 * v.2.2.2,
    v.1 + 3 * v.2.2.1 + 2 * v.2.2.2, v.2.1 + v.2.2.1 + 3 * v.2.2.2)

/-- Coefficient vector of `(3 + sqrt 2 + sqrt 3)^n` in the basis `1, sqrt 2, sqrt 3, sqrt 6`. -/
def coords (n : ℕ) : ℕ × ℕ × ℕ × ℕ := step^[n] (1, 0, 0, 0)

/-- A377115: the coefficient of `sqrt 3` in `(3 + sqrt 2 + sqrt 3)^n`. -/
def a (n : ℕ) : ℕ := (coords n).2.2.1

/-- Clark Kimberling's conjecture (general part): for every prime `p` the indices `n` with
`p ∣ a n` form an infinite set whose difference sequence is eventually periodic, stated as
eventual periodicity of its indicator. -/
theorem main : ∀ p : ℕ, p.Prime →
    {n : ℕ | p ∣ a n}.Infinite ∧
      ∃ N T : ℕ, 0 < T ∧ ∀ n : ℕ, N ≤ n → (p ∣ a (n + T) ↔ p ∣ a n) := by
  sorry

end OMA.S_oeis_a377115_c2
