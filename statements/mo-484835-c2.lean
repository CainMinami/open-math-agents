-- corrects: mo-484835
import Mathlib

/-!
"Topologically dense transversals for equivalence relations", https://mathoverflow.net/questions/484835
Credit: @pankajarm
The question defines weakly and strongly transversally dense equivalence relations and asks for names, references and
results. `main` proves results only. (1) In a second countable space, if every nonempty open set meets infinitely many
classes, then the relation is weakly dense. (2) On an infinite space whose closed sets are the finite sets and the whole
space (as for the closed points of an irreducible curve), weakly dense, strongly dense and "infinitely many classes"
are equivalent. (3) The relation "`a ^ m = b ^ n` for some nonzero integers `m, n`" on the unit circle, suggested by
Joe Silverman in a comment, is weakly but not strongly dense; The Other Terry pointed out there that it is not strongly
dense. (4) Silverman's second example, `a - b` an even integer on `ℚ` with the topology of (2), is strongly dense.
This is a partial answer: it gives no standard names or references, and varieties of higher dimension are not treated.
-/

namespace OMA.S_mo_484835_c2

/-- `T` contains exactly one point of each class of `r`. -/
def IsTransversal {X : Type} (r : Setoid X) (T : Set X) : Prop :=
  ∀ x : X, ∃! y : X, y ∈ T ∧ r x y

/-- Some transversal is dense. -/
def WeaklyDense {X : Type} [TopologicalSpace X] (r : Setoid X) : Prop :=
  ∃ T, IsTransversal r T ∧ Dense T

/-- Every transversal is dense. -/
def StronglyDense {X : Type} [TopologicalSpace X] (r : Setoid X) : Prop :=
  ∀ T, IsTransversal r T → Dense T

/-- The closed sets are exactly the finite sets and the whole space. -/
def HasCofiniteTopology (X : Type) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, IsClosed s ↔ s = Set.univ ∨ s.Finite

theorem main :
    (∀ (X : Type) [TopologicalSpace X] [SecondCountableTopology X] (r : Setoid X),
      (∀ U : Set X, IsOpen U → U.Nonempty → {q : Quotient r | ∃ x ∈ U, Quotient.mk r x = q}.Infinite) →
      WeaklyDense r) ∧
    (∀ (X : Type) [TopologicalSpace X] [Infinite X] (r : Setoid X), HasCofiniteTopology X →
      (StronglyDense r ↔ Infinite (Quotient r)) ∧ (WeaklyDense r ↔ Infinite (Quotient r))) ∧
    (∃ r : Setoid Circle, (∀ a b, r a b ↔ ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ a ^ m = b ^ n) ∧
      WeaklyDense r ∧ ¬ StronglyDense r) ∧
    (∃ r : Setoid ℚ, (∀ a b, r a b ↔ ∃ k : ℤ, a - b = 2 * k) ∧
      ∀ τ : TopologicalSpace ℚ, @HasCofiniteTopology ℚ τ → @StronglyDense ℚ τ r) := by sorry

end OMA.S_mo_484835_c2
