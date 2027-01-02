-- corrects: mo-371744
import Mathlib

/-!
# Recognition of posets of antichains of prescribed size
https://mathoverflow.net/questions/371744

An exact finite matrix criterion for both classes asked about by Sam Hopkins.
A tuple satisfying Independent enumerates an antichain without repetitions.
The range condition in Represents identifies different enumerations of the
same set. The order equivalence implies injectivity by antisymmetry.

The test uses only the input order Q and natural numbers. Each row names k
points. A positive w reserves another w names for a maximum antichain.
The matrix may identify names by mutual comparison. Every independent
selection of k names must agree with a row modulo these identifications.
For w = 0 there is no width restriction. For the penultimate layer, deleting
one point at a time from a maximum antichain bounds the search by |Q|.
-/

namespace OMA.S_mo_371744_c2

def Independent {X : Type} (r : X → X → Prop) {n : ℕ} (a : Fin n → X) : Prop :=
  ∀ i j, r (a i) (a j) → i = j

def Represents (Q P : Type) [PartialOrder Q] [PartialOrder P] (k : ℕ) : Prop :=
  ∃ a : Q → Fin k → P,
    (∀ q, Independent (· ≤ ·) (a q)) ∧
    (∀ b : Fin k → P, Independent (· ≤ ·) b → ∃ q, Set.range b = Set.range (a q)) ∧
    (∀ q t, q ≤ t ↔ ∀ i, ∃ j, a q i ≤ a t j)

def Width (P : Type) [PartialOrder P] (w : ℕ) : Prop :=
  (∃ b : Fin w → P, Independent (· ≤ ·) b) ∧
  ¬ ∃ b : Fin (w + 1) → P, Independent (· ≤ ·) b

abbrev Names (Q : Type) (k w : ℕ) := (Q × Fin k) ⊕ Fin w

def row {Q : Type} {k w : ℕ} (q : Q) (i : Fin k) : Names Q k w := .inl (q, i)

def MatrixTest (Q : Type) [PartialOrder Q] (k w : ℕ) : Prop :=
  ∃ r : Names Q k w → Names Q k w → Prop,
    (∀ x, r x x) ∧
    (∀ x y z, r x y → r y z → r x z) ∧
    (∀ q, Independent r (row q)) ∧
    (∀ q t, q ≤ t ↔ ∀ i, ∃ j, r (row q i) (row t j)) ∧
    (∀ b : Fin k → Names Q k w, Independent r b →
      ∃ q, ∀ x, (∃ i, r x (b i) ∧ r (b i) x) ↔
                 (∃ j, r x (row q j) ∧ r (row q j) x)) ∧
    (w ≠ 0 → Independent r Sum.inr ∧
      ¬ ∃ b : Fin (w + 1) → Names Q k w, Independent r b)

theorem main : ∀ (Q : Type) [PartialOrder Q] [Finite Q],
    (∀ k : ℕ, (∃ (P : Type) (_ : PartialOrder P) (_ : Finite P), Represents Q P k) ↔
      MatrixTest Q k 0) ∧
    ((∃ (P : Type) (_ : PartialOrder P) (_ : Finite P) (k : ℕ),
        Width P (k + 1) ∧ Represents Q P k) ↔
      ∃ k : ℕ, k + 1 ≤ Nat.card Q ∧ MatrixTest Q k (k + 1)) := by
  sorry

end OMA.S_mo_371744_c2
