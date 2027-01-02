-- corrects: oeis-a139262
import Mathlib

/-!
# A139262: two-element antichains in ordered trees, Bergot's formula and Mathar's recurrence

Source: https://oeis.org/A139262
Entry (offset 0): Total number of two-element anti-chains over all ordered trees on n edges.
Data: 0, 0, 1, 8, 47, 244, 1186, 5536, 25147, ...
Formulas: 2*a(n) = (n+1)*A000984(n) - 4^n (J. M. Bergot, Feb 02 2013, without a proof in the entry).
Conjecture: n*(n-2)*a(n) + 2*(-4*n^2+9*n-3)*a(n-1) + 8*(n-1)*(2*n-3)*a(n-2) = 0 (R. J. Mathar,
Feb 03 2013). Robert Israel notes in the entry that it follows from Bergot's formula.

Correction. The earlier edition `oeis-a139262` takes Bergot's formula as the definition of a(n), so
it says nothing about trees. Here a(n) is the count that the entry names. Bergot's formula is part of
the statement, and Mathar's recurrence is stated for the count itself.

Encoding. The root of an ordered tree is comparable to every vertex, so it is in no two-element
antichain, and the other n vertices form an ordered forest. The forest is written as a binary tree:
`node _ c s` is a first tree whose root has the forest `c` of subtrees below it, followed by the
forest `s` of the remaining trees. Mathlib's `treesOfNumNodesEq n` is the finite set of all of them
with n nodes. `V t` is the type of vertices of the forest, and `Anc x y` says that x is y or an
ancestor of y. An antichain is a set of vertices in which no two different ones are related.
Checked by a separate enumeration for n <= 7.
-/

namespace OMA.S_oeis_a139262_c2

/-- The vertices of the ordered forest `t`: the root of the first tree, the vertices below it, and
the vertices of the remaining trees. -/
def V : BinaryTree Unit → Type
  | .nil => Empty
  | .node _ c s => Option (V c) ⊕ V s

/-- `x` is `y` or an ancestor of `y`. -/
def Anc : (t : BinaryTree Unit) → V t → V t → Prop
  | .nil, _, _ => True
  | .node _ _ _, .inl none, .inl _ => True
  | .node _ _ _, .inl (some _), .inl none => False
  | .node _ c _, .inl (some x), .inl (some y) => Anc c x y
  | .node _ _ s, .inr x, .inr y => Anc s x y
  | .node _ _ _, .inl _, .inr _ => False
  | .node _ _ _, .inr _, .inl _ => False

/-- The number of two-element antichains of the forest `t`. -/
noncomputable def antichains (t : BinaryTree Unit) : ℕ :=
  {s : Set (V t) | s.ncard = 2 ∧ IsAntichain (Anc t) s}.ncard

/-- A139262(n): two-element antichains over all ordered trees on `n` edges. -/
noncomputable def a (n : ℕ) : ℕ := ∑ t ∈ BinaryTree.treesOfNumNodesEq n, antichains t

/-- Bergot's formula and Mathar's recurrence. -/
theorem main :
    (∀ n : ℕ, 2 * (a n : ℤ) = ((n : ℤ) + 1) * ((2 * n).choose n : ℤ) - 4 ^ n) ∧
    (∀ n : ℕ, 2 ≤ n →
      (n : ℤ) * ((n : ℤ) - 2) * a n + 2 * (-4 * (n : ℤ) ^ 2 + 9 * (n : ℤ) - 3) * a (n - 1) +
        8 * ((n : ℤ) - 1) * (2 * (n : ℤ) - 3) * a (n - 2) = 0) := by
  sorry

end OMA.S_oeis_a139262_c2
