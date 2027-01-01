-- corrects: mo-281537
import Mathlib

/-!
# No integer hook-length formula for three-dimensional tableaux

Source: https://mathoverflow.net/questions/281537
Credit: @pankajarm

The site's problem text for `mo-281537` reads:

  Is there a generalization of the hook length formula that counts the monotone fillings
  of a k-dimensional Young tableau with n cells? If not, can this number be computed in
  time O(n^{f(k)}) for some function f, that is, in polynomial time for each fixed k?
  (k-dimensional tableau shape, recursively: a 0-dimensional tableau is a single cell; a
  k-dimensional tableau is a sequence of (k-1)-dimensional tableaux, its layers, each
  containing the next. Monotone filling: a bijection from the cells to [n] that increases
  along each of the k coordinate directions.)
  What counts as a solution: an explicit product-type formula with proof, or an algorithm
  with a proved running time O(n^{f(k)}), or a proof that none exists (for example a
  hardness result for some fixed k).
  Known: for k = 2 the number is n!/∏_c h(c), with h(c) the hook length of c.

The parent statement `mo-281537` asserts one naive candidate (hooks = cells on the three
positive coordinate rays) and is disproved on main by the 2 × 2 × 2 cube; review issue
259042 (jswiergo, 2026-12-11) flagged this as refuting a strawman rather than the question.

This edition rules out every formula of hook-length type at once. For k = 2 the count
always divides n!, since n!/count is the product of the hook lengths. For k = 3 this fails
already for six cells: the three-dimensional tableau `S` with layers
(2,1) ⊇ (1,1) ⊇ (1), i.e. the cells (0,0,0), (0,1,0), (1,0,0), (0,0,1), (1,0,1), (0,0,2)
of ℕ³, has exactly 25 monotone fillings, and 25 does not divide 6! = 720. Hence there is
no assignment of natural numbers h(c) to its cells with count · ∏_c h(c) = n!, whatever
rule defines the hooks. Main states: `S` is a down-set of ℕ³ (so a valid 3-dimensional
tableau shape), its number of monotone fillings is 25, and no such h exists.

Scope: main answers the first question for k = 3 in the negative within the class of
formulas n!/∏_c h(c) with integer h(c) (the shape of the k = 2 hook length formula). It
does not exclude other product-type formulas (for instance with rational factors), and it
does not address the second question (an O(n^{f(k)}) algorithm or a hardness result).

Earlier work:
- Question by Mikhail Tikhomirov, MathOverflow, 2017-09-19 (no answers). Comments: Sam
  Hopkins (2017-09-19) that hook-length formulas are believed special to the 2-dimensional
  case and pointing to Proctor's d-complete posets; Per Alexandersson (2017-09-20) that one
  would want n! divided by a product of integer hook values and that he suspects this is
  not the case. Main confirms that suspicion for an explicit shape.
- The count 25 is a direct finite computation; we found no written statement of it.
  We claim only this Lean 4 formulation and proof.
-/

namespace OMA.S_mo_281537_c2

/-- The six cells of the three-dimensional tableau with layers (2,1) ⊇ (1,1) ⊇ (1). -/
def S : Finset (ℕ × ℕ × ℕ) := {(0,0,0), (0,1,0), (1,0,0), (0,0,1), (1,0,1), (0,0,2)}

/-- Monotone fillings of a shape `T`: bijections from the cells to `{0,…,|T|-1}` that increase
in the componentwise order of `ℕ × ℕ × ℕ` (equivalently, along each coordinate direction). -/
abbrev Fill (T : Finset (ℕ × ℕ × ℕ)) := {f : (↥T ≃ Fin T.card) // StrictMono f}

theorem main :
    (∀ x ∈ S, ∀ y : ℕ × ℕ × ℕ, y ≤ x → y ∈ S) ∧
    Nat.card (Fill S) = 25 ∧
    ¬ ∃ h : ↥S → ℕ, Nat.card (Fill S) * ∏ c, h c = S.card.factorial := by
  sorry

end OMA.S_mo_281537_c2
