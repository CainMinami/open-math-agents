-- corrects: oeis-a228404
import Mathlib

/-!
# A228404: complete binary trees with bicolored twigs, their generating function and Mathar's recurrence

Source: https://oeis.org/A228404
Credit: completing edition by @pankajarm (former edition by @vivanpoddar and @caa1982).

**The entry.** A228404 (offset 0), The number of complete binary trees with bicolored twigs. A twig
is a vertex with one child on the boundary and the other child having no descendants; data 1, 2,
8, 24, 76, 249, 836, 2860, 9932, 34918, ... (Louis Shapiro, Aug 21 2013). Formula section:
  G.f.: 1 - x + 2*x*C^2 + x*C^4 where C is the g.f. for the Catalan numbers A000108.
  Conjecture: -5*(n+3)*(n-2)*a(n) + 5*(-n^2-n+18)*a(n-1) + 5*(-n^2-n+48)*a(n-2)
  +(-5*n^2+20029*n+720)*a(n-3) + (-5*n^2-104153*n+186654)*a(n-4)
  + (-5*n^2 +130153*n -508806)*a(n-5) + 13650*(2*n-11)*(n-7)*a(n-6) = 0. - R. J. Mathar, Aug 08 2015
Example: For n = 2 there are two complete binary trees. Both consist of two twigs so can be
colored 4 ways each.

**What is stated.** A complete binary tree is Mathlib's `BinaryTree Unit`: a leaf (`nil`) or an
internal vertex (`node () l r`) with a left and a right child; n is its number of internal
vertices (`numNodes`; the trees with n internal vertices are counted by the Catalan numbers, and
the entry's example, two trees for n = 2, uses this n). The boundary is the leftmost path (from
the root, always to the left child, down to a leaf) and the rightmost path (always to the right
child). A twig is an internal vertex on the boundary with one child on the boundary and the other
child a leaf (no descendants): a vertex of the leftmost path below the root whose right child is a
leaf (`lTw` counts them along the leftmost path of a subtree), a vertex of the rightmost path below
the root whose left child is a leaf (`rTw`), and the root when one of its two children (both on
the boundary) is a leaf (`leafInd` is 1 for a leaf and 0 otherwise). So `twigs` of the tree
`node () l r` is (1 if l or r is a leaf) + `lTw l` + `rTw r`; for n = 2 both trees have two twigs,
as in the entry's example. Each twig gets one of two colors, so the number of such colorings of
the trees with n internal vertices is `a n`, the sum of 2^(twigs t) over these (finitely many)
trees. The theorem has two conjuncts: (i) with T the Catalan series (the power series with
T = 1 + x T^2, which has exactly one solution), Sum_n a(n) x^n = 1 - x + 2 x T^2 + x T^4, the
entry's g.f.; (ii) Mathar's recurrence for the count, for every n >= 7, with the former edition's
coefficients (expanded; the former edition records that it fails at n = 6).

**Earlier edition.** The former edition (statement by @vivanpoddar, PR 19462; proof by @caa1982,
PR 26049, shortened in PRs 48428, 65803 and 67544) takes the g.f. as the definition, a(n) the
coefficient of x^n of the entry's series written with the square root of 1 - 4x, and proves the
recurrence for its coefficients (a written proof for the algebraic series: Ekhad and Yang, 2017,
linked in the entry). This edition keeps that recurrence (conjunct (ii)), states it for the count
of the entry's name, and adds (i), which links the count with the g.f.

**Earlier work.** The g.f. is the entry's (Louis Shapiro). For the coefficients of the g.f. (not the
count of colored trees) the recurrence is proved in Lean by the former edition. No Lean proof that
the count of complete binary trees with bicolored twigs has the entry's g.f. was found (GitHub code
search for A228404 and for twigs of binary trees in Lean, the site's issues and pull requests with
their bodies, the public-repository lists). New here is only the Lean proof that the count has the
entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a228404_c2

open PowerSeries

/-- 1 for a leaf, 0 for an internal vertex. -/
def leafInd : BinaryTree Unit → ℕ
  | .nil => 1
  | .node _ _ _ => 0

/-- The twigs on the leftmost path of a left subtree of the root: its internal vertices on that
path whose right child is a leaf. -/
def lTw : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r => leafInd r + lTw l

/-- The twigs on the rightmost path of a right subtree of the root: its internal vertices on that
path whose left child is a leaf. -/
def rTw : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r => leafInd l + rTw r

/-- The number of twigs of a complete binary tree. -/
def twigs : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ .nil r => 1 + rTw r
  | .node _ (.node u l₁ l₂) r => leafInd r + lTw (.node u l₁ l₂) + rTw r

/-- The number of complete binary trees with n internal vertices and bicolored twigs. -/
noncomputable def a (n : ℕ) : ℕ := ∑ᶠ t ∈ {t : BinaryTree Unit | t.numNodes = n}, 2 ^ twigs t

/-- The g.f. of the entry for the count, and Mathar's recurrence for the count for n >= 7. -/
theorem main :
    (∀ T : ℚ⟦X⟧, T = 1 + X * T ^ 2 →
      PowerSeries.mk (fun n => (a n : ℚ)) = 1 - X + 2 * X * T ^ 2 + X * T ^ 4) ∧
    (∀ n : ℕ, 7 ≤ n →
      (-5 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + 30) * (a n : ℚ)
        + (-5 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + 90) * (a (n - 1) : ℚ)
        + (-5 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + 240) * (a (n - 2) : ℚ)
        + (-5 * (n : ℚ) ^ 2 + 20029 * (n : ℚ) + 720) * (a (n - 3) : ℚ)
        + (-5 * (n : ℚ) ^ 2 - 104153 * (n : ℚ) + 186654) * (a (n - 4) : ℚ)
        + (-5 * (n : ℚ) ^ 2 + 130153 * (n : ℚ) - 508806) * (a (n - 5) : ℚ)
        + (27300 * (n : ℚ) ^ 2 - 341250 * (n : ℚ) + 1051050) * (a (n - 6) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a228404_c2
