-- corrects: mo-425283
import Mathlib

/-!
# A direct combinatorial form of COMP (MathOverflow 425283)

Use the first-block decomposition of a noncrossing partition. If the block
containing the first point has k points, there are k ordered gaps (including
the final suffix), each carrying an independent noncrossing partition.
Represent these k children of a plane tree by a right spine of k links,
with the gap trees hanging on the left. The empty partition is a leaf.
Thus points are links, and block sizes are lengths of maximal right spines.

For N_n[N_1,N_2,...], a block of k points carries a choice of an inner
partition on k points. Store its k gap trees at the k links of this inner
partition, in preorder. This is the type Decor below. At the root, following
only the last two fields gives the inner partition, and reading the first
fields gives the ordered list of outer gap trees. Conversely, given any
nonempty inner tree and one decorated gap per link, filling those slots
in preorder determines exactly one nonempty Decor. Empty means no block.
Thus the decomposition permits arbitrary independent choices of labels.

A profile is the multiset of subscripts in a monomial with independent
variables c_i. The bijection must double every subscript, so replacing
c_(2i) by c_i on the even side gives COMP coefficient by coefficient.
-/

namespace OMA.S_mo_425283_c2

inductive Tree where
  | leaf
  | link (gap rest : Tree)

def Tree.points : Tree → ℕ
  | .leaf => 0
  | .link a b => a.points + b.points + 1

/-- The accumulator counts points already seen in the current block. -/
def Tree.profile : Tree → ℕ → Multiset ℕ
  | .leaf, k => if k = 0 then 0 else {k}
  | .link a b, k => a.profile 0 + b.profile (k + 1)

inductive Decor where
  | empty
  | slot (outerGap innerGap innerRest : Decor)

def Decor.inner : Decor → Tree
  | .empty => .leaf
  | .slot _ b c => .link b.inner c.inner

/-- Each link of the label occupies one point of the outer block. -/
def Decor.points : Decor → ℕ
  | .empty => 0
  | .slot a b c => a.points + b.points + c.points + 1

/-- Product of the monomials in the outer gaps, excluding the root label. -/
def Decor.gapProfile : Decor → Multiset ℕ
  | .empty => 0
  | .slot a b c => (a.inner.profile 0 + a.gapProfile) + b.gapProfile + c.gapProfile

def Decor.profile (d : Decor) := d.inner.profile 0 + d.gapProfile

def Composed (n : ℕ) := {d : Decor // d.points = n}

def EvenBlocks (n : ℕ) :=
  {t : Tree // t.points = 2 * n ∧ ∀ k ∈ t.profile 0, Even k}

theorem main : ∀ n : ℕ, ∃ e : Composed n ≃ EvenBlocks n,
    ∀ d : Composed n, (e d).val.profile 0 = d.val.profile.map (fun k => 2 * k) := by
  sorry

end OMA.S_mo_425283_c2
