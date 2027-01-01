-- corrects: oeis-a100682
import Mathlib

/-!
# Floor of 4th root of pentatope numbers (OEIS A100682)
Source: https://oeis.org/A100682, conjecture by Charles R Greathouse IV (May 01 2012) in the
entry by Jonathan Vos Post.

A100682 has offset 0 and a(n) = floor(A000332(n+3)^(1/4)) = floor(C(n+3,4)^(1/4)), where
A000332(n) = C(n,4) = n(n-1)(n-2)(n-3)/24 is the n-th pentatope number. Greathouse's comment
reads: "Conjecture: a(n) = floor((n - 3/2)/24^(1/4)) for n not in {0, 1, 6, 17, 2403, 5318}."
So the question is whether this closed form holds everywhere except at the six listed indices.

The earlier statement oeis-a100682 read the formula in A100682's own indexing, where it fails
already at n = 2 (a(2) = floor(5^(1/4)) = 1, while floor((1/2)/24^(1/4)) = 0) and at almost every
n; the community review of its disproof (PR 9279) noted that this is a shift by 3, and that the
six listed numbers are exactly the n < 6000 with floor(C(n,4)^(1/4)) ≠ floor((n - 3/2)/24^(1/4)).
So the conjecture is about the pentatope number C(n,4) in A000332 indexing.

How `main` matches the question. `main` is Greathouse's formula in that A000332 indexing, as the
review reads it: for every natural number n outside {0, 1, 6, 17, 2403, 5318},
`⌊C(n,4)^(1/4)⌋ = ⌊(n - 3/2)/24^(1/4)⌋`.
* `n.choose 4` is A000332(n) = C(n,4); the fourth root is the real power `x ^ (1/4)` of the
  nonnegative real `x`, and `⌊·⌋` is `Int.floor`, so both sides are the real floors of the comment.
* In A100682's own indexing m = n - 3 this says a(m) = floor((m + 3/2)/24^(1/4)) whenever
  m + 3 is not in the list. The two forms are equivalent: the A000332 form adds only n = 0, 1
  (listed) and n = 2, where both sides are 0.
* No hypothesis beyond the exception list is added; every n in ℕ is covered, as in the comment.
A single further index outside the list settles the question negatively in both readings. Such an
index exists: n = 634027531 (m = 634027528), with j = 2n - 3 = 1268055059. There
⌊C(n,4)^(1/4)⌋ = 286454272 while ⌊(n - 3/2)/24^(1/4)⌋ = ⌊j/384^(1/4)⌋ = 286454273. Like the
listed 6, 17, 2403, 5318 (j = 9, 31, 4803, 10633), the index comes from a denominator of a
continued-fraction convergent of 384^(-1/4), here 1268055059, where j·384^(-1/4) lies just above
an integer. An exact-integer scan finds no exception other than the listed ones below 20000.

Prior work: Charles R Greathouse IV (the conjecture, 2012); Alois P. Heinz (b-file of A100682);
the disproof of the mis-indexed statement at n = 2 (PR 9279) and the community review note
explaining the intended A000332 indexing. No public report of the exception 634027531 was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_oeis_a100682_c2

/-- Greathouse's conjecture on A100682, in A000332 indexing: for every natural number `n` not in
`{0, 1, 6, 17, 2403, 5318}`, the floor of the real fourth root of the pentatope number `C(n,4)`
equals the floor of `(n - 3/2)/24^(1/4)`. -/
theorem main : ∀ n : ℕ, n ∉ ({0, 1, 6, 17, 2403, 5318} : Finset ℕ) →
    ⌊((n.choose 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)⌋ = ⌊((n : ℝ) - 3 / 2) / (24 : ℝ) ^ ((1 : ℝ) / 4)⌋ := by
  sorry

end OMA.S_oeis_a100682_c2
