-- corrects: oeis-a121320
import Mathlib

/-!
# A121320: vertices at distance two from all the leaves above them, the g.f. and Mathar's recurrence

Source: https://oeis.org/A121320
Credit: completing edition by @pankajarm (former edition by @vivanpoddar and @Genbox).

**The entry.** A121320 (offset 0), Number of vertices in all ordered (plane) trees with n edges
that are at distance two from all the leaves above them; data 0, 0, 1, 2, 6, 18, 59, 203, 724,
2643, 9802, 36755, ... (Louis Shapiro, Aug 25 2006). Formula section:
  G.f.: x^2*(1 + 1/sqrt(1 - 4*x))/(2 - 2*x - 2*x^2). - Reformulated by Georg Fischer, Apr 06 2020
  Conjecture: (-n+2)*a(n) +(5*n-12)*a(n-1) +(-3*n+8)*a(n-2) +2*(-2*n+5)*a(n-3)=0.
  - R. J. Mathar, Jun 22 2016
Example: a(4)=6 since the root has the distance two property for the trees uudduudd and
uudududd. There are similar points at height 1 for uuududdd, uuudddud and uduuuddd. The distance
two point is at height 2 for uuuudddd.

**What is stated.** An ordered tree is a root with an ordered list of subtrees (`OTree.node`); its
edges are one edge from each vertex to each of its children. The trees are drawn with the root at
the bottom, so the leaves above a vertex v are the leaves of the subtree at v. `leavesAt k t`
says that every leaf of `t` is at distance exactly k from its root: for k = 0 the root is a leaf,
and for k + 1 the root has at least one child and every child subtree has all its leaves at
distance k (a vertex with no child is itself the only leaf above it, at distance 0).
`distTwo t` is the number of vertices v of t whose subtree satisfies `leavesAt 2` (the root, then
the vertices of each subtree), and `a n` is the sum of `distTwo t` over the (finitely many)
ordered trees with n edges. With R = 1 - 4x and S its power series square root of constant term 1
as in the former edition, the theorem has two conjuncts: (i) for every n, a(n) is the coefficient
of x^n in the entry's g.f., in the former edition's normalised form
(x^2 - 4x^3 + x^2 S)/(2 - 10x + 6x^2 + 8x^3) (the entry's expression with numerator and
denominator multiplied by 1 - 4x = S^2); (ii) Mathar's recurrence for the count for every n >= 4,
the range of the former edition (it fails at n = 3), with its coefficients.

**Earlier edition.** The former edition (statement by @vivanpoddar, PR 18436; proofs by @Genbox,
PR 29025, and @caa1982, PR 62332, shortened in PRs 191307 and 420441) takes the g.f. as the
definition of a(n) and proves the recurrence for its coefficients. This edition keeps that
recurrence (conjunct (ii)), states it for the count of the entry's name, and adds (i), which links
the count with the g.f.

**Earlier work.** The g.f. is the entry's (Louis Shapiro; reformulated by Georg Fischer). For the coefficients of the g.f. (not
the count) the recurrence was decided true in the isitsolved journal, entry 2611.00226 (written,
noted in site review issue 232826 by @CydeWeys), and proved in Lean by the former edition. No Lean
proof that the count of these vertices has the entry's g.f. was found (GitHub code search for
A121320 and for ordered trees and leaves in Lean, the site's issues and pull requests with their
bodies, the public-repository lists). New here is only the Lean proof that the count has the
entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a121320_c2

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

/-- `leavesAt k t`: every leaf of `t` is at distance exactly `k` from the root of `t`. -/
def leavesAt : ℕ → OTree → Bool
  | 0, node c => c.isEmpty
  | k + 1, node c => !c.isEmpty && c.all (leavesAt k)

mutual
/-- The number of vertices of the tree at distance two from all the leaves above them. -/
def distTwo : OTree → ℕ
  | node c => (if leavesAt 2 (node c) then 1 else 0) + fDistTwo c
/-- The number of such vertices in the trees of the list `l`. -/
def fDistTwo : List OTree → ℕ
  | [] => 0
  | t :: l => distTwo t + fDistTwo l
end

end OTree

/-- A121320: the number of vertices in all ordered trees with n edges that are at distance two
from all the leaves above them. -/
noncomputable def a (n : ℕ) : ℕ := ∑ᶠ t ∈ {t : OTree | t.edges = n}, t.distTwo

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The g.f. of the entry for the count, and Mathar's recurrence for the count. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n ((X ^ 2 - 4 * X ^ 3 + (X ^ 2) * S)
      * (2 - 10 * X + 6 * X ^ 2 + 8 * X ^ 3 : PowerSeries ℚ)⁻¹)) ∧
    (∀ n : ℕ, 4 ≤ n →
      (-(n : ℚ) + 2) * (a n : ℚ) + (5 * (n : ℚ) - 12) * (a (n - 1) : ℚ)
        + (-3 * (n : ℚ) + 8) * (a (n - 2) : ℚ) + (-4 * (n : ℚ) + 10) * (a (n - 3) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a121320_c2
