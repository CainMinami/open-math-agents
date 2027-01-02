-- corrects: oeis-a071684
import Mathlib

/-!
# A071684: plane trees with an odd number of leaves, their generating function and Mathar's recurrence

Source: https://oeis.org/A071684
Credit: completing edition by @pankajarm (former edition by @ivillar and @thatoneguy006).

**The entry.** A071684 (offset 1), Number of plane trees with n edges and having an odd number of
leaves; data 1, 1, 2, 7, 22, 66, 212, 715, 2438, 8398, 29372, 104006, ... (Sen-peng Eu, Jun 23
2002). Formula section:
  G.f.: (1/4)*((1+4*x^2)^(1/2) - (1-4*x)^(1/2)-2*x)/x. - Vladeta Jovovic, Apr 19 2003
  a(0)=0; a(n) = Sum_{k = 0..floor(n/2)} (1/n)*C(n,2*k+1)*C(n,2*k) for n>0. - Paul Barry, Jan 25 2007
  Conjecture: n*(n+1)*(10*n-37)*a(n) + 2*n*(5*n^2-42*n+91)*a(n-1) + 4*(-40*n^3+270*n^2-560*n+357)*a(n-2)
  + 8*(n-3)*(5*n^2-42*n+91)*a(n-3) - 16*(n-4)*(25*n-51)*(2*n-7)*a(n-4) = 0. - R. J. Mathar, Jul 05 2018
Example: a(3) = 2 because among the 5 plane 3-trees there are 2 trees with odd number of leaves.

**What is stated.** A plane tree is a root with an ordered list of subtrees (`OTree.node`); its
edges are one edge from each vertex to each of its children, and its leaves are the vertices with
no children (`leaves`; the tree with one vertex and no edge has one leaf). For n >= 1, `a n` is
the number of plane trees with n edges and an odd number of leaves (a finite set; the count is
`Set.ncard`); `a 0 = 0`, below the offset, as in Barry's formula. The theorem has two conjuncts:
(i) the entry's g.f. with the division by x cleared: for the power series T, W over ℚ with
T^2 = 1-4x, W^2 = 1+4x^2 and constant terms 1 (the branches (1-4x)^(1/2), (1+4x^2)^(1/2)),
4x Sum_n a(n) x^n = W - T - 2x; these are the former edition's hypotheses on T and W;
(ii) Mathar's recurrence for the count, for every n >= 4 (the range of the former edition, with
a(0) = 0), its coefficients word for word.

**Earlier edition.** The former edition (statement by @ivillar, PRs 29003 and 32837; proof by
@thatoneguy006, PR 37281, shortened by @Ixionnyu, PR 384749) takes the g.f. as the definition of
a(n) and proves the recurrence for its coefficients. This edition keeps that recurrence (conjunct
(ii)), states it for the count of the entry's name, and adds (i), which links the count with the
g.f.

**Earlier work.** The count is the subject of S.-P. Eu, S.-C. Liu and Y.-N. Yeh, Odd or even on
plane trees, Discrete Math. 281 (2004), 189-196 (the entry's reference); the g.f. is Jovovic's. For
the coefficients of the g.f. (not the tree count) the recurrence is proved in Lean by the former
edition. In Lean, TauCetiProject/TauCeti (Combinatorics/Enumerative/Catalan/Narayana.lean) counts
Dyck words by peaks with the Narayana numbers, and google-deepmind/formal-papers
(PaperLib/Combinatorics/Enumerative/TreeLukasiewicz/Series.lean) identifies outdegree-weighted sums
over ordered trees with an implicit tree series; neither states the number of plane trees with an
odd number of leaves or its g.f. No Lean proof of that was found (GitHub code search for A071684,
for plane trees and leaves in Lean, the site's issues and pull requests with their bodies, the
public-repository lists). New here is only the Lean proof that the tree count has the entry's
g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a071684_c2

open PowerSeries

/-- A plane (ordered) tree: a root with an ordered list of subtrees. -/
inductive OTree : Type
  | node : List OTree → OTree

namespace OTree

mutual
/-- The number of edges of a plane tree. -/
def edges : OTree → ℕ
  | node c => fEdges c
/-- The number of edges of the tree whose root has the subtrees `l`: one edge from the root to
each of them, plus their own edges. -/
def fEdges : List OTree → ℕ
  | [] => 0
  | t :: l => edges t + 1 + fEdges l
end

mutual
/-- The number of leaves (vertices with no children) of a plane tree. -/
def leaves : OTree → ℕ
  | node [] => 1
  | node (t :: l) => leaves t + fLeaves l
/-- The number of leaves of the trees of the list `l`. -/
def fLeaves : List OTree → ℕ
  | [] => 0
  | t :: l => leaves t + fLeaves l
end

end OTree

/-- A071684: for n >= 1, the number of plane trees with n edges and an odd number of leaves;
`a 0 = 0`. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else Set.ncard {t : OTree | t.edges = n ∧ Odd t.leaves}

/-- The g.f. of the entry for the count (division by x cleared), and Mathar's recurrence for the
count. -/
theorem main :
    (∀ T W : ℚ⟦X⟧, T ^ 2 = 1 - 4 * X → coeff 0 T = 1 → W ^ 2 = 1 + 4 * X ^ 2 → coeff 0 W = 1 →
      4 * X * PowerSeries.mk (fun n => (a n : ℚ)) = W - T - 2 * X) ∧
    (∀ n : ℕ, 4 ≤ n →
      (-37 * (n : ℚ) - 27 * (n : ℚ) ^ 2 + 10 * (n : ℚ) ^ 3) * (a n : ℚ) +
        (182 * (n : ℚ) - 84 * (n : ℚ) ^ 2 + 10 * (n : ℚ) ^ 3) * (a (n - 1) : ℚ) +
        (1428 - 2240 * (n : ℚ) + 1080 * (n : ℚ) ^ 2 - 160 * (n : ℚ) ^ 3) * (a (n - 2) : ℚ) +
        (-2184 + 1736 * (n : ℚ) - 456 * (n : ℚ) ^ 2 + 40 * (n : ℚ) ^ 3) * (a (n - 3) : ℚ) +
        (22848 - 23440 * (n : ℚ) + 7632 * (n : ℚ) ^ 2 - 800 * (n : ℚ) ^ 3) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a071684_c2
