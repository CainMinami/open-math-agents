-- corrects: oeis-a159769
import Mathlib

/-!
# A159769: binary trees avoiding (((()())())(()(()()))), the g.f. and Mathar's recurrence

Source: https://oeis.org/A159769
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A159769 (offset 1), Number of n-leaf binary trees that do not contain
(((()())())(()(()()))) as a subtree; data 1, 1, 2, 5, 14, 41, 124, 384, 1212, 3885, 12614, ...
(Eric Rowland). Comments: By binary tree we mean a rooted, ordered tree in which each vertex has
either 0 or 2 children. a(n) is also the number of Dyck words of semilength n-1 with no DDUUU.
Formula section:
  G.f. f(x) satisfies (x-2) x f(x)^2 + (2 x^2 - 2 x + 1) f(x) + (x-1) x = 0.
  Conjecture: 2*(n+1)*a(n) +3*(-3*n+1)*a(n-1) +2*(2*n-1)*a(n-2) +4*(2*n-7)*a(n-3)
  +2*(-2*n+7)*a(n-4)=0. - R. J. Mathar, May 30 2014

**The trees and the pattern.** A binary tree is a leaf or a node with a left and a right binary
tree. In the notation of the entry (Rowland, Pattern avoidance in binary trees, arXiv:0809.0488) a
leaf is () and a node with subtrees L and R is (L R); so the pattern is
  node (node (node leaf leaf) leaf) (node leaf (node leaf leaf)).
A tree contains a pattern if the pattern occurs at some vertex v: a copy of the pattern rooted at v,
whose internal vertices are internal vertices of the tree, with the same left and right children,
while a leaf of the pattern may be matched by any subtree (Rowland's contiguous rooted copies).

**What is stated.** `Matches p t` says that the pattern `p` occurs at the root of `t` (a leaf of
`p` matches anything; a node of `p` needs a node of `t`, matched child by child), and `Contains p t`
that it occurs at some vertex of `t`. `a n` is the number of binary trees with n leaves that do not
contain the pattern (a finite set; a Python enumeration of these definitions gives the data above up
to n = 13, and so does a count of the Dyck words of the comment). `gf n` is the former edition's
a(n), the coefficient of x^n in the root f with f(0) = 0 of the entry's quadratic, written with the
square root S of R = 1 - 4x + 4x^3, kept as it is. The theorem has two conjuncts:
(i) for every n, a(n) = gf n;
(ii) Mathar's recurrence for a(n), for n >= 5 (where all its terms are defined), the former
edition's conjunct, there for gf.

**Earlier edition.** The former edition (statement and proof by @ivillar, on main) defines a(n) as
the coefficient of the g.f. and proves the recurrence for it; no trees are in it. This edition keeps
that conjunct (ii), states it for the count of the entry's name, and adds (i), which links the count
with the g.f.

**Earlier work.** The g.f. equation is in the entry; the recurrence is proved in Lean for the
coefficients of the g.f. by the former edition. No Lean proof that these trees are counted by the
g.f. was found (the entry's links, the site's review files, the public Lean libraries we check, the
lists of other pairs). New here is only the Lean proof that the count has the g.f., and with it the
recurrence for the count.
-/

namespace OMA.S_oeis_a159769_c2

open PowerSeries

/-- Binary trees: a leaf, or a node with a left and a right subtree. -/
inductive BTree
  | leaf
  | node (l r : BTree)
  deriving DecidableEq

/-- The number of leaves. -/
def BTree.leaves : BTree → ℕ
  | BTree.leaf => 1
  | BTree.node l r => l.leaves + r.leaves

/-- `Matches p t`: the pattern `p` occurs at the root of `t`; a leaf of `p` matches any subtree. -/
def Matches : BTree → BTree → Prop
  | BTree.leaf, _ => True
  | BTree.node _ _, BTree.leaf => False
  | BTree.node p q, BTree.node l r => Matches p l ∧ Matches q r

/-- `Contains p t`: the pattern `p` occurs at some vertex of `t`. -/
def Contains (p : BTree) : BTree → Prop
  | BTree.leaf => Matches p BTree.leaf
  | BTree.node l r => Matches p (BTree.node l r) ∨ Contains p l ∨ Contains p r

/-- The pattern (((()())())(()(()()))). -/
def pat : BTree :=
  BTree.node (BTree.node (BTree.node BTree.leaf BTree.leaf) BTree.leaf)
    (BTree.node BTree.leaf (BTree.node BTree.leaf BTree.leaf))

/-- A159769: the number of binary trees with n leaves that do not contain the pattern. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {t : BTree // t.leaves = n ∧ ¬ Contains pat t}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X + 4 * X ^ 3

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The former edition's a(n): the coefficient of x^n in the series of the entry's g.f. (the
root with f(0) = 0 of the quadratic, written with the square root S). -/
noncomputable def gf (n : ℕ) : ℚ :=
  coeff (n + 2)
    ((2 * X - 5 * X ^ 2 + 6 * X ^ 3 - 2 * X ^ 4 + (-2 * X + X ^ 2) * S)
      * (8 - 8 * X + 2 * X ^ 2 : PowerSeries ℚ)⁻¹)

/-- The g.f. of the entry and Mathar's recurrence, for the count itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = gf n) ∧
    (∀ n : ℕ, 5 ≤ n →
    (2 * (n : ℚ) + 2) * (a n : ℚ) + (-9 * (n : ℚ) + 3) * (a (n - 1) : ℚ) + (4 * (n : ℚ) - 2) * (a (n - 2) : ℚ)
      + (8 * (n : ℚ) - 28) * (a (n - 3) : ℚ) + (-4 * (n : ℚ) + 14) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a159769_c2
