-- corrects: mo-345253
import Mathlib

/-!
MathOverflow 345253, https://mathoverflow.net/questions/345253

We give sufficient and necessary conditions (separately) in the setting of
effectively presented algebraic dcpos. A map is computable when its trace
on numbered compact elements is recursively enumerable. Indeed, given an
enumeration of the approximants of x, one can enumerate the output
approximants by joining that enumeration with the trace. Directed density,
Scott continuity and compactness ensure this recovers exactly f(x).

The positive criterion uses a well quasi-order on input compacts and on
the reverse order of output compacts. The obstruction uses a computably
indexed infinite antichain and two strictly comparable output compacts.
The last clause specializes it to the lazy naturals.
-/
namespace OMA.S_mo_345253_c2

/-- Numbered compact basis, allowing repetitions. -/
structure Presentation (D : Type) [PartialOrder D] where
  basis : ℕ → D
  dcpo : ∀ s : Set D, s.Nonempty → DirectedOn (· ≤ ·) s → ∃ x, IsLUB s x
  compact : ∀ i (s : Set D) x, s.Nonempty → DirectedOn (· ≤ ·) s →
    IsLUB s x → basis i ≤ x → ∃ y ∈ s, basis i ≤ y
  dense : ∀ x, let s := Set.range basis ∩ Set.Iic x;
                s.Nonempty ∧ DirectedOn (· ≤ ·) s ∧ IsLUB s x
  effective : PrimrecRel fun i j => basis i ≤ basis j

variable {A B : Type} [PartialOrder A] [PartialOrder B]

def MapComputable (a : Presentation A) (b : Presentation B) (f : A → B) : Prop :=
  REPred fun p : ℕ × ℕ => b.basis p.2 ≤ f (a.basis p.1)

/-- The compact order determines the algebraic dcpo up to isomorphism.
Code 2n denotes n successors of bottom, and 2n+1 denotes the numeral n.
The supremum of the unbounded chain of prefixes is the infinite element. -/
def LazyNaturals (a : Presentation A) : Prop :=
  (∀ m n, a.basis (2*m) ≤ a.basis (2*n) ↔ m ≤ n) ∧
  (∀ m n, a.basis (2*m) ≤ a.basis (2*n+1) ↔ m ≤ n) ∧
  (∀ m n, ¬ a.basis (2*m+1) ≤ a.basis (2*n)) ∧
  (∀ m n, a.basis (2*m+1) ≤ a.basis (2*n+1) ↔ m = n)

theorem main :
    (∀ {A B : Type} [PartialOrder A] [PartialOrder B]
        (a : Presentation A) (b : Presentation B),
      (Set.range a.basis).IsPWO →
      (Set.range (fun j => OrderDual.toDual (b.basis j))).IsPWO →
      ∀ f : A → B, ScottContinuous f → MapComputable a b f) ∧
    (∀ {A B : Type} [PartialOrder A] [PartialOrder B]
        (a : Presentation A) (b : Presentation B),
      (∀ f : A → B, ScottContinuous f → MapComputable a b f) →
      (∃ i j, b.basis i < b.basis j) →
      ∀ e : ℕ → ℕ, Computable e →
      ¬ (∀ m n, a.basis (e m) ≤ a.basis (e n) → m = n)) ∧
    (∀ {D : Type} [PartialOrder D] (d : Presentation D), LazyNaturals d →
      ∃ f : D → D, ScottContinuous f ∧ ¬ MapComputable d d f) := by sorry

end OMA.S_mo_345253_c2
