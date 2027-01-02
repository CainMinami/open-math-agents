-- corrects: oeis-a036766
import Mathlib

/-!
# A036766: ordered rooted trees with all outdegrees at most four, the g.f. and Mathar's recurrence

Source: https://oeis.org/A036766
Credit: completing edition by @pankajarm (former edition by @Heart-galaxy).

**The entry.** A036766 (offset 0), Number of ordered rooted trees with n non-root nodes and all
outdegrees <= four; data 1, 1, 2, 5, 14, 41, 125, 393, 1265, 4147, 13798, ... (N. J. A. Sloane).
Comment: a(n) is the number of ordered unlabeled rooted trees on n+1 nodes where each node has no
more than 4 children (Geoffrey Critzer). Formula section:
  G.f.: A(x) satisfies A(x) = 1+x*A(x)+x^2*A(x)^2+x^3*A(x)^3+x^4*A(x)^4. - Vladimir Kruchinin
  Conjecture: -3*(3*n+2)*(133*n-347)*(3*n+4)*(n+1)*a(n) +(111457*n^4-364730*n^3+228995*n^2
  +19310*n-33312)*a(n-1) +5*(-68503*n^4+346618*n^3-590627*n^2+397748*n-90564)*a(n-2)
  -25*(n-2)*(1933*n^3-9435*n^2+14354*n-7518)*a(n-3) -125*(n-2)*(n-3)*(1333*n^2-4384*n+2718)*a(n-4)
  -625*(733*n-400)*(n-2)*(n-3)*(n-4)*a(n-5)=0. - R. J. Mathar, Aug 04 2015
  (The PARI program of the entry: a(n) is coefficient n+1 of serreverse(x/polcyclo(5)).)

**The trees.** An ordered rooted tree is a root with an ordered list of subtrees; its non-root
nodes are the roots of the subtrees, of their subtrees, and so on, so their number is the number of
edges. The outdegree of a node is its number of children.

**What is stated.** `OTree` is a node with a list of subtrees. `OTree.edges` counts the non-root
nodes (one for each subtree plus the nodes inside it), `OTree.Ok` says that every node has at most
four children. `a n` is the number of trees with n non-root nodes and all outdegrees at most four
(a finite set; a Python enumeration of these definitions gives the data above up to n = 11). The
power series A of the former edition is kept as it is: q = 1 + x + x^2 + x^3 + x^4, F = x/q, Y the
compositional inverse of F, A = q(Y), so that x A = Y (the PARI program of the entry). The theorem
has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in A;
(ii) Mathar's recurrence for a(n), for n >= 5 (where all its terms are defined), the former
edition's conjunct, there for the coefficients of A.

**Earlier edition.** The former edition (statement by @Heart-galaxy, proof on main) defines a(n)
as the coefficient of x^n in A and proves the recurrence for it; no trees are in it. This edition
keeps that conjunct (ii), states it for the count of the entry's name, and adds (i), which links
the count with A.

**Earlier work.** The g.f. equation is in the entry (Kruchinin; it is the standard root
decomposition of the trees); the recurrence is proved in Lean for the coefficients of A by the
former edition. No Lean proof that these trees are counted by A was found (the entry's links, the
site's review files, the public Lean libraries we check, the lists of other pairs). New here is
only the Lean proof that the count has the g.f. A, and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a036766_c2

noncomputable def q : Polynomial ℚ := 1+Polynomial.X+Polynomial.X^2+Polynomial.X^3+Polynomial.X^4

noncomputable def qs : PowerSeries ℚ := (q : PowerSeries ℚ)

noncomputable def F : PowerSeries ℚ := PowerSeries.X*qs⁻¹

noncomputable def Y : PowerSeries ℚ := F.substInvOfIsUnit (by
  have h : PowerSeries.coeff 1 F = 1 := by simp [F,qs,q]
  rw [h]
  exact isUnit_one)

noncomputable def ev (p : Polynomial ℚ) : PowerSeries ℚ := Polynomial.aeval Y p

noncomputable def A : PowerSeries ℚ := ev q

/-- Ordered rooted trees: a node together with the list of its subtrees, in order. -/
inductive OTree : Type
  | node : List OTree → OTree

mutual
/-- The number of non-root nodes of a tree (its number of edges). -/
def OTree.edges : OTree → ℕ
  | .node cs => forestEdges cs
/-- The number of nodes of a list of trees, all counted: one for each root plus the non-root
nodes of each tree. -/
def forestEdges : List OTree → ℕ
  | [] => 0
  | t :: ts => 1 + t.edges + forestEdges ts
end

mutual
/-- Every node of the tree has at most four children. -/
def OTree.Ok : OTree → Prop
  | .node cs => cs.length ≤ 4 ∧ forestOk cs
/-- All trees of the list satisfy `OTree.Ok`. -/
def forestOk : List OTree → Prop
  | [] => True
  | t :: ts => t.Ok ∧ forestOk ts
end

/-- A036766: the number of ordered rooted trees with n non-root nodes and all outdegrees at most
four. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {t : OTree // t.edges = n ∧ t.Ok}

/-- The g.f. of the entry and Mathar's recurrence, for the count itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = PowerSeries.coeff n A) ∧
    (∀ n : ℕ, 5 ≤ n →
    -3*(3*(n : ℚ)+2)*(133*(n : ℚ)-347)*(3*(n : ℚ)+4)*((n : ℚ)+1)*(a n : ℚ) +
      (111457*(n : ℚ)^4-364730*(n : ℚ)^3+228995*(n : ℚ)^2+19310*(n : ℚ)-33312)*(a (n-1) : ℚ) +
      5*(-68503*(n : ℚ)^4+346618*(n : ℚ)^3-590627*(n : ℚ)^2+397748*(n : ℚ)-90564)*(a (n-2) : ℚ) -
      25*((n : ℚ)-2)*(1933*(n : ℚ)^3-9435*(n : ℚ)^2+14354*(n : ℚ)-7518)*(a (n-3) : ℚ) -
      125*((n : ℚ)-2)*((n : ℚ)-3)*(1333*(n : ℚ)^2-4384*(n : ℚ)+2718)*(a (n-4) : ℚ) -
      625*(733*(n : ℚ)-400)*((n : ℚ)-2)*((n : ℚ)-3)*((n : ℚ)-4)*(a (n-5) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a036766_c2
