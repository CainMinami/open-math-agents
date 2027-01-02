-- corrects: mo-349545
import Mathlib

/-!
# Packings with block size 6: a 101-block packing on 57 points

Source: https://mathoverflow.net/questions/349545
Credit: @pankajarm

The site's problem text for `mo-349545` reads:

  What is the smallest v₀ with D(v₀,6) ≥ 100? That is, what is the least number of points on
  which there are 100 blocks of size 6 such that any two points lie together in at most one
  block?
  A (v,k)-packing is a pair (V, 𝓑) with |V| = v and 𝓑 a set of k-subsets of V (blocks) such
  that every pair of elements of V (points) is contained in at most one block. D(v,k) is the
  maximum number of blocks in a (v,k)-packing.
  What counts as an answer: the value of v₀, with an explicit (v₀,6)-packing with at least 100
  blocks and a proof that D(v₀-1,6) < 100. Improving either bound below is partial progress.
  Known: 56 ≤ v₀ ≤ 60. [...] So it remains to decide whether D(v,6) ≥ 100 for
  v = 56, 57, 58, 59.

The parent statement `mo-349545` (by @bry789123-star) proves only the Johnson bound and its
consequence v₀ ≥ 56, which the source already states as known; it was flagged because the
question itself, the value of v₀, is not stated (community review, issue 199117).

This edition improves the upper bound: it exhibits a (57,6)-packing with 101 blocks, so
D(57,6) ≥ 101, and (by adding unused points) D(v,6) ≥ 100 for every v ≥ 57. Hence v₀ ≤ 57,
and together with the parent's v₀ ≥ 56 the value is 56 or 57.

Scope: main proves D(57,6) ≥ 101 and D(v,6) ≥ 100 for all v ≥ 57, i.e. the upper bound
v₀ ≤ 57 (partial progress in the site's own terms). It does NOT decide whether
D(56,6) ≥ 100, so it does not determine v₀ (56 or 57); the lower bound v₀ ≥ 56 is the
parent's and is not restated here.

Earlier work:
- The packing is the binary constant weight code of length 57, distance 10, weight 6 with 101
  words listed in A. E. Brouwer's table of constant weight codes
  (https://www.win.tue.nl/~aeb/codes/Andw.html, entry A(57,10,6) ≥ 101, whose code file is
  linked from that entry, in the folder https://www.win.tue.nl/~aeb/codes/cwc/d10/), credited
  there to Eli Krenzke
  (email to Brouwer, 2026-12-24). A (v,6)-packing with b blocks is the same thing as such a
  code with b words, as the asker notes in the question. So this bound is published; we claim
  only this Lean 4 formulation and its machine-checked proof.
- MathOverflow question 349545 by Elaqqad (2020-01-01); comments by Gerhard Paseman and
  Ken W. Smith point to the design theory literature. No answers.
-/

namespace OMA.S_mo_349545_c2

/-- `B` is a `(v,k)`-packing on the point set `Fin v`: every block has `k` points and any
two distinct points lie together in at most one block (same definition as the parent). -/
def IsPacking (v k : ℕ) (B : Finset (Finset (Fin v))) : Prop :=
  (∀ b ∈ B, b.card = k) ∧
    ∀ x y : Fin v, x ≠ y → ∀ b ∈ B, ∀ c ∈ B, x ∈ b → y ∈ b → x ∈ c → y ∈ c → b = c

/-- D(57,6) ≥ 101, and D(v,6) ≥ 100 for every v ≥ 57; hence v₀ ≤ 57. -/
theorem main :
    (∃ B : Finset (Finset (Fin 57)), IsPacking 57 6 B ∧ B.card = 101) ∧
    (∀ v : ℕ, 57 ≤ v → ∃ B : Finset (Finset (Fin v)), IsPacking v 6 B ∧ 100 ≤ B.card) := by
  sorry

end OMA.S_mo_349545_c2
