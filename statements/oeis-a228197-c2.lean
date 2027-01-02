-- corrects: oeis-a228197
import Mathlib

/-!
# A228197: ordered trees with bicolored boundary edges, their generating function and Mathar's recurrence

Source: https://oeis.org/A228197
Credit: completing edition by @pankajarm (former edition by @vivanpoddar and @caa1982).

**The entry.** A228197 (offset 0), Number of n-edge ordered trees with bicolored boundary edges;
data 1, 2, 8, 36, 160, 692, 2928, 12200, 50304, 205940, ... (Louis Shapiro, Aug 20 2013). Formula section:
  G.f.: (1+4*x^2*B^2*C)/(1-2*x), C is the Catalan g.f. (see A000108) and B =(1-4*x)^(-1/2) is the
  g.f. for the central binomial coefficients (A000984).
  Conjecture: (-n+1)*a(n) +2*(5*n-8)*a(n-1) +4*(-8*n+17)*a(n-2) +16*(2*n-5)*a(n-3)=0.
  - R. J. Mathar, Aug 25 2013
Example: When n=3 edges there are A000108(3)= 5 ordered trees. Four of these consist of three
boundary edges each contributing 2^3 trees to the count. The last, UDUDUD, has two boundary edges
giving the last 2^2 trees for a total of 36.

**What is stated.** An ordered tree is a root with an ordered list of subtrees (`OTree.node`); its
edges are one edge from each vertex to each of its children. Its boundary edges are the edges of
its leftmost path (from the root, always to the first child, down to a leaf; `leftLen` edges) and
of its rightmost path (always to the last child; `rightLen` edges). The two paths share their
edges down to the first vertex with two or more children, and no edge after it, so the number of
boundary edges `boundary` is 0 for the one-vertex tree, 1 + (that of the subtree) when the root has
one child, and (1 + leftLen of the first subtree) + (1 + rightLen of the last subtree) when the
root has two or more children (as in the entry's example: 3 for four of the trees with 3 edges
and 2 for UDUDUD). Coloring each boundary edge in one of two colors, a tree gives
2^boundary colored trees, and `a n` is the sum of 2^boundary over the (finitely many) ordered
trees with n edges. With R = 1 - 4x and S its power series square root of constant term 1 as in
the former edition, the theorem has two conjuncts: (i) for every n, a(n) is the coefficient of x^n
in the entry's g.f., in the former edition's normalised form
(1 - 2x - 2x S)/(1 - 6x + 8x^2) (the entry's expression with numerator and denominator multiplied
by 1 - 4x); (ii) Mathar's recurrence for the count for every n >= 3 (it involves a(n-3) and the
offset is 0), with the former edition's coefficients.

**Earlier edition.** The former edition (statement by @vivanpoddar, PR 19460; proof by @caa1982,
PR 25164, shortened in PRs 48424, 54915 and 191545) takes the g.f. as the definition of a(n) and
proves the recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)),
states it for the count of the entry's name, and adds (i), which links the count with the g.f.

**Earlier work.** The g.f. is the entry's; Benedict W. J. Irwin noted in the entry (Sep 16 2016) a
closed form that satisfies the recurrence. For the coefficients of the g.f. (not the tree count)
the recurrence is proved in Lean by the former edition. No Lean proof that the count of ordered
trees with bicolored boundary edges has the entry's g.f. was found (GitHub code search for
A228197 and for ordered trees in Lean, the site's issues and pull requests with their bodies, the
public-repository lists). New here is only the Lean proof that the count has the entry's g.f.,
and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a228197_c2

open PowerSeries

/-- An ordered (plane) tree: a root with an ordered list of subtrees. -/
inductive OTree : Type
  | node : List OTree → OTree

namespace OTree

mutual
/-- The number of edges of an ordered tree. -/
def edges : OTree → ℕ
  | node c => fEdges c
/-- The number of edges of the tree whose root has the subtrees `l`: one edge from the root to
each of them, plus their own edges. -/
def fEdges : List OTree → ℕ
  | [] => 0
  | t :: l => edges t + 1 + fEdges l
end

mutual
/-- The number of edges of the leftmost path from the root. -/
def leftLen : OTree → ℕ
  | node c => fLeft c
/-- The number of edges of the leftmost path from a root with the subtrees `l`. -/
def fLeft : List OTree → ℕ
  | [] => 0
  | t :: _ => leftLen t + 1
end

mutual
/-- The number of edges of the rightmost path from the root. -/
def rightLen : OTree → ℕ
  | node c => fRight c
/-- The number of edges of the rightmost path from a root with the subtrees `l`. -/
def fRight : List OTree → ℕ
  | [] => 0
  | [t] => rightLen t + 1
  | _ :: u :: l => fRight (u :: l)
end

/-- The number of boundary edges: the edges of the leftmost or of the rightmost path. -/
def boundary : OTree → ℕ
  | node [] => 0
  | node [t] => boundary t + 1
  | node (t :: u :: l) => fLeft (t :: u :: l) + fRight (t :: u :: l)

end OTree

/-- A228197: the number of n-edge ordered trees with bicolored boundary edges, the sum of
2^(boundary edges) over the ordered trees with n edges. -/
noncomputable def a (n : ℕ) : ℕ := ∑ᶠ t ∈ {t : OTree | t.edges = n}, 2 ^ t.boundary

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The g.f. of the entry for the count, and Mathar's recurrence for the count. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n ((1 - 2 * X + (-2 * X) * S)
      * (1 - 6 * X + 8 * X ^ 2 : PowerSeries ℚ)⁻¹)) ∧
    (∀ n : ℕ, 3 ≤ n →
      (-(n : ℚ) + 1) * (a n : ℚ) + (10 * (n : ℚ) - 16) * (a (n - 1) : ℚ)
        + (-32 * (n : ℚ) + 68) * (a (n - 2) : ℚ) + (32 * (n : ℚ) - 80) * (a (n - 3) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a228197_c2
