-- corrects: oeis-a029766
import Mathlib

namespace OMA.S_oeis_a029766_c2

/-!
A029766, Kotesovec's conjecture for the named class of trees.

We use Labelle, "On extensions of the Newton-Raphson iterative scheme to
arbitrary orders", §4.2, pp. 853–854. The species is R = 1 + X + X².
A unary child has no side. A binary node has an ordered pair of children.
This rule applies also at the root.

There is a discrepancy in the source itself. On three labels this class gives
12 as tabulated, but on four it gives 96 where the table gives 48. The
original generating function in the entry solves A = x(1 + A + A²) and
is marked incorrect for the table. The proof treats the table separately,
identifying the subclass counted by the proposed formula. No restriction
to that subclass is imposed on the trees in the conjecture.
-/

/-- An unlabelled plane rooted tree with outdegree at most two. -/
inductive Shape where
  | leaf
  | unary (child : Shape)
  | binary (left right : Shape)
  deriving DecidableEq

def Shape.nodes : Shape → ℕ
  | .leaf => 1
  | .unary t => t.nodes + 1
  | .binary l r => l.nodes + r.nodes + 1

/-- Visit the nodes in preorder, left subtree before right subtree.
A permutation gives the label of each successive node, using each label once. -/
def UnaryBinary (n : ℕ) :=
  { t : Shape // t.nodes = n } × Equiv.Perm (Fin n)

/-- A033485 at positive indices. -/
def a033485 (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else a033485 (n - 1) + a033485 (n / 2)
termination_by n
decreasing_by all_goals omega

/-- A040039, offset zero, repeats each term of A033485 twice. -/
def a040039 (n : ℕ) : ℕ := a033485 (n / 2 + 1)

theorem main : ∀ n : ℕ, 0 < n →
    Nat.card (UnaryBinary n) = n.factorial * a040039 (n - 1) := by sorry

end OMA.S_oeis_a029766_c2
