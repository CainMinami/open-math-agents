-- corrects: oeis-a159772
import Mathlib

/-!
# A159772: binary trees avoiding (()((((()())())())())), the g.f. and Mathar's recurrence

Source: https://oeis.org/A159772
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A159772 (offset 1), Number of n-leaf binary trees that do not contain
(()((((()())())())())) as a subtree; data 1, 1, 2, 5, 14, 41, 124, 384, 1210, 3865, 12482, ...
(Eric Rowland). Comments: By binary tree we mean a rooted, ordered tree in which each vertex has
either 0 or 2 children. a(n) is also the number of Dyck words of semilength n-1 with no DUUUU.
Formula section:
  G.f.: x/(1-x*G(x)) where G(x) is g.f. of A036765. - Andrew Howroyd, Dec 04 2017
  (A036765: its g.f. A satisfies A = 1 + z*A + (z*A)^2 + (z*A)^3, Emeric Deutsch.)
  Conjecture: 2*(n-1)*(2*n-3)*a(n) +(-43*n^2+172*n-177)*a(n-1) +4*(44*n^2-266*n+411)*a(n-2)
  +8*(-43*n^2+358*n-741)*a(n-3) +96*(3*n^2-29*n+69)*a(n-4) -128*(n-4)*(n-6)*a(n-5)
  +512*(n-6)*(n-7)*a(n-6)=0. - R. J. Mathar, May 30 2014

**The trees and the pattern.** A binary tree is a leaf or a node with a left and a right binary
tree. In the notation of the entry (Rowland, Pattern avoidance in binary trees, arXiv:0809.0488) a
leaf is () and a node with subtrees L and R is (L R); so the pattern is
  node leaf (node (node (node (node leaf leaf) leaf) leaf) leaf).
A tree contains a pattern if the pattern occurs at some vertex v: a copy of the pattern rooted at v,
whose internal vertices are internal vertices of the tree, with the same left and right children,
while a leaf of the pattern may be matched by any subtree (Rowland's contiguous rooted copies).

**What is stated.** `Matches p t` says that the pattern `p` occurs at the root of `t` (a leaf of
`p` matches anything; a node of `p` needs a node of `t`, matched child by child), and `Contains p t`
that it occurs at some vertex of `t`. `a n` is the number of binary trees with n leaves that do not
contain the pattern (a finite set; a Python enumeration of these definitions gives the data above up
to n = 13, and so does a count of the Dyck words of the comment). The theorem takes, as the former
edition does, power series T and G over the rationals with T = 1 + x T + x^2 T^2 + x^3 T^3 (the
g.f. of A036765, the one power series solution) and G (1 - x T) = x, and has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in G;
(ii) Mathar's recurrence for a(n), for n >= 6 (where all its terms are defined), the former
edition's conjunct, there for the coefficients of G.

**Earlier edition.** The former edition (statement and proof by @ivillar, on main) states the
recurrence for the coefficients of G only; no trees are in it. This edition keeps that conjunct
(ii), states it for the count of the entry's name, and adds (i), which links the count with G.

**Earlier work.** The g.f. is in the entry (Howroyd); the recurrence is proved in Lean for the
coefficients of G by the former edition. No Lean proof that these trees are counted by G was found
(the entry's links, the site's review files, the public Lean libraries we check, the lists of other
pairs). New here is only the Lean proof that the count has the g.f. G, and with it the recurrence
for the count.
-/

namespace OMA.S_oeis_a159772_c2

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

/-- The pattern (()((((()())())())())). -/
def pat : BTree :=
  BTree.node BTree.leaf (BTree.node (BTree.node (BTree.node (BTree.node BTree.leaf BTree.leaf)
    BTree.leaf) BTree.leaf) BTree.leaf)

/-- A159772: the number of binary trees with n leaves that do not contain the pattern. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {t : BTree // t.leaves = n ∧ ¬ Contains pat t}

/-- The g.f. of the entry and Mathar's recurrence, for the count itself. -/
theorem main : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T ^ 2 + X ^ 3 * T ^ 3 →
    G * (1 - X * T) = X →
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 6 ≤ n →
      (6 - 10 * (n : ℚ) + 4 * (n : ℚ) ^ 2) * (a n : ℚ) + (-177 + 172 * (n : ℚ) - 43 * (n : ℚ) ^ 2) * (a (n - 1) : ℚ) +
        (1644 - 1064 * (n : ℚ) + 176 * (n : ℚ) ^ 2) * (a (n - 2) : ℚ) + (-5928 + 2864 * (n : ℚ) - 344 * (n : ℚ) ^ 2) * (a (n - 3) : ℚ) +
        (6624 - 2784 * (n : ℚ) + 288 * (n : ℚ) ^ 2) * (a (n - 4) : ℚ) + (-3072 + 1280 * (n : ℚ) - 128 * (n : ℚ) ^ 2) * (a (n - 5) : ℚ) +
        (21504 - 6656 * (n : ℚ) + 512 * (n : ℚ) ^ 2) * (a (n - 6) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a159772_c2
