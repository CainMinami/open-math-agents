-- corrects: mo-235641
import Mathlib

/-!
https://mathoverflow.net/questions/235641

For an arbitrary finite Bayesian network split the editable vertices into
interior I and boundary B (include every editable parent of an observed
vertex in B). R is the entire observed side. Edges from R back into the
editable side are allowed subject to acyclicity. A table reads the full
assignment but depends only on parents, so source rows are constant.

Eliminate the interior separately for each proposed set of edits. The
change of the resulting boundary message must be orthogonal to the fixed
observed likelihood for each observation. This allows cancellation across
boundary states. The arbitrary interior assignment d used to evaluate
that likelihood has no effect.
-/

namespace OMA.S_mo_235641_c2

variable {I B R D : Type}

abbrev Vertex (I B R : Type) := I ⊕ (B ⊕ R)
abbrev Table (I B R D : Type) :=
  Vertex I B R → (Vertex I B R → D) → D → ℝ

def assignment (i : I → D) (b : B → D) (y : R → D) : Vertex I B R → D :=
  Sum.elim i (Sum.elim b y)

variable [Fintype I] [Fintype B] [Fintype R] [Fintype D]
  [DecidableEq I] [DecidableEq B] [DecidableEq R]

def Valid (E : Vertex I B R → Vertex I B R → Prop) (p : Table I B R D) : Prop :=
  (∀ v x a, 0 ≤ p v x a) ∧ (∀ v x, ∑ a, p v x a = 1) ∧
  ∀ v x z, (∀ u, E u v → x u = z u) → p v x = p v z

noncomputable def editable (p : Table I B R D) (i : I → D) (b : B → D) (y : R → D) :=
  (∏ u, p (.inl u) (assignment i b y) (i u)) *
  (∏ u, p (.inr (.inl u)) (assignment i b y) (b u))

noncomputable def observed (p : Table I B R D) (i : I → D) (b : B → D) (y : R → D) :=
  ∏ u, p (.inr (.inr u)) (assignment i b y) (y u)

noncomputable def message (p : Table I B R D) (b : B → D) (y : R → D) :=
  ∑ i : I → D, editable p i b y

noncomputable def measureValue (p : Table I B R D) (f : (R → D) → ℝ) :=
  ∑ y : R → D, ∑ b : B → D, ∑ i : I → D, editable p i b y * observed p i b y * f y

theorem main : ∀ (I B R D : Type) [Fintype I] [Fintype B] [Fintype R] [Fintype D]
    [DecidableEq I] [DecidableEq B] [DecidableEq R] [Nonempty D]
    (E : Vertex I B R → Vertex I B R → Prop)
    (rank : Vertex I B R → ℕ),
    (∀ u v, E u v → rank u < rank v) →
    (∀ i r, ¬ E (.inl i) (.inr (.inr r))) →
    ∀ (p q : Table I B R D), Valid E p → Valid E q →
    (∀ r, p (.inr (.inr r)) = q (.inr (.inr r))) →
    ∀ d : I → D,
    (∀ f, measureValue p f = measureValue q f) ↔
    ∀ y : R → D, (∑ b : B → D, (message q b y - message p b y) *
      observed p d b y) = 0 := by sorry

end OMA.S_mo_235641_c2
