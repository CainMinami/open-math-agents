-- corrects: oeis-a332759
import Mathlib

/-!
# A332759: involutions in a Sylow 2-subgroup of the symmetric group, and sharp constants

Source: https://oeis.org/A332759 (OEIS Foundation, CC BY-SA 4.0)
Conjecture: Vaclav Kotesovec. Credit: @pankajarm

The OEIS name line of A332759 (offset 0) reads:

  Number of involutions (plus identity) in a fixed Sylow 2-subgroup of the
  symmetric group of degree n.

The site's problem text for `oeis-a332759` reads:

  Let a(n) be the number of elements x with x^2 = 1 (the involutions and the
  identity) in a Sylow 2-subgroup of the symmetric group S_n (OEIS A332759).
  The asymptotic growth of a(n) is described there with two constants A and B.
  Is it true that B = 1 and A = 0.409091077245262341747187571213565366725933766222357989...?
  Definitions: if n = sum_i 2^(k_i) is the binary expansion of n, then
  a(n) = prod_i b(k_i), where b(0) = 1 and b(k+1) = b(k)^2 + 2^(2^k - 1).
  Put c = lim b(k)^(1/2^k) = 1.61166263990964... The stated values are those of
  A = liminf a(n)/c^n and B = limsup a(n)/c^n.
  What counts as a solution: a proof of both values, with A determined at least
  to the digits shown, or a proof that one of them is wrong.

The merged parent statement `oeis-a332759` (@darylmartis) defines `a n` only by the
entry's binary-product formula and proves the two sharp constants for that formula. It
never defines a Sylow 2-subgroup of the symmetric group or counts its elements, so the
clause of the site text and of the OEIS name that a(n) IS that count is missing.

This completing edition keeps the parent's definitions of `b` and `a` and its conjunct
word for word, and adds the omitted clause: for every n ≥ 0 and for EVERY Sylow
2-subgroup `P` of the symmetric group on `Fin n` (Mathlib's `Sylow 2`), the number of
permutations `x ∈ P` with `x ^ 2 = 1` (the involutions of `P` together with the
identity) equals `a n`. All Sylow 2-subgroups are conjugate, so this is the count in
a fixed one, whichever is fixed. For n = 0 and n = 1 the group is trivial and the count
is 1 = a 0 = a 1.

Earlier work:
- Parent statement @darylmartis; the proof of the sharp constants is the merged upstream
  `proofs/oeis-a332759.lean`, reused with credit to its authors.
- The description of the Sylow 2-subgroups as products of iterated wreath products
  (one factor per binary digit of n) is classical (Kaloujnine, Weisner); the OEIS entry
  by Nick Krempel states the recursion b(k+1) = b(k)^2 + 2^(2^k - 1). Mathlib provides
  `Sylow.mulEquivIteratedWreathProduct` for degrees that are prime powers; the proof uses it.
- We claim only this Lean 4 formulation and the proof of the counting clause.
-/

namespace OMA.S_oeis_a332759_c2

/-- The entry's count on a block of `2 ^ k` points (OEIS A332757), as in the parent. -/
def b : ℕ → ℕ
  | 0 => 1
  | k + 1 => b k ^ 2 + 2 ^ (2 ^ k - 1)

/-- The entry's binary-product formula, as in the parent. -/
def a (n : ℕ) : ℕ := ∏ i ∈ n.bitIndices.toFinset, b i

/-- The parent's sharp constants (word for word) and the counting clause: in every Sylow
2-subgroup of the symmetric group of degree `n`, the elements with square one number `a n`. -/
theorem main :
    (∃ C A : ℝ,
      16116626399 / 10 ^ 10 ≤ C ∧ C < 16116626400 / 10 ^ 10 ∧
      409091077245262341747187571213565366725933766222357989 / 10 ^ 54 ≤ A ∧
      A < 409091077245262341747187571213565366725933766222357990 / 10 ^ 54 ∧
      (∀ n : ℕ, 0 < n → A * C ^ n < (a n : ℝ) ∧ (a n : ℝ) < C ^ n) ∧
      Filter.liminf (fun n : ℕ => (a n : ℝ) / C ^ n) Filter.atTop = A ∧
      Filter.limsup (fun n : ℕ => (a n : ℝ) / C ^ n) Filter.atTop = 1) ∧
    ∀ n : ℕ, ∀ P : Sylow 2 (Equiv.Perm (Fin n)),
      Nat.card {x : Equiv.Perm (Fin n) // x ∈ P ∧ x ^ 2 = 1} = a n := by
  sorry

end OMA.S_oeis_a332759_c2
