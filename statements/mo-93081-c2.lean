-- corrects: mo-93081
import Mathlib

/-!
# Selectivity of the generic ultrafilter (MathOverflow 93081)

We state the forcing theorem internally to the ground universe. Conditions are
positive representatives of P(ω)/fin. A name for a total function is given by
the relations "p forces f(n) = k", persistent under strengthening, with dense
decisions at each coordinate.

For each name we exhibit a single ground-model dense set, defined by comprehension.
An M-generic ultrafilter meets these sets for every name in M. We quantify over
families of names so that genericity is relative, never requiring a filter in the
ground universe meeting all dense sets of that very universe. The first conclusion
is the forcing assertion itself, independent of existence of any such filter.
-/

namespace OMA.S_mo_93081_c2

abbrev Condition := {A : Set ℕ // A.Infinite}

def Refines (q p : Condition) : Prop :=
  ∃ b : ℕ, ∀ i ≥ b, i ∈ q.val → i ∈ p.val

def DenseBelowAll (D : Set Condition) : Prop :=
  ∀ p, ∃ q, Refines q p ∧ q ∈ D

structure FunctionName where
  forces : Condition → ℕ → ℕ → Prop
  persistent : ∀ {p q n k}, Refines q p → forces p n k → forces q n k
  unique : ∀ {p n k l}, forces p n k → forces p n l → k = l
  decide : ∀ (n : ℕ) (p : Condition), ∃ q, Refines q p ∧ ∃ k, forces q n k

def Homogeneous (f : ℕ → ℕ) (A : Set ℕ) : Prop :=
  (∃ c, ∀ i ∈ A, f i = c) ∨ StrictMonoOn f A

def Witnesses (t : FunctionName) : Set Condition :=
  {q | ∃ f : ℕ → ℕ, (∀ n, t.forces q n (f n)) ∧ Homogeneous f q.val}

def Interprets (U : Ultrafilter ℕ) (t : FunctionName) (f : ℕ → ℕ) : Prop :=
  ∀ n, ∃ p : Condition, p.val ∈ U ∧ t.forces p n (f n)

theorem main :
    (∀ t : FunctionName, DenseBelowAll (Witnesses t)) ∧
    ∃ D : FunctionName → Set Condition, (∀ t, DenseBelowAll (D t)) ∧
    ∀ (M : Set FunctionName) (U : Ultrafilter ℕ),
      (∀ A ∈ U, Set.Infinite A) →
      (∀ t ∈ M, ∃ p ∈ D t, p.val ∈ U) →
      (∀ t ∈ M, ∃ f, Interprets U t f) ∧
      (∀ t ∈ M, ∀ f, Interprets U t f →
        ∃ q : Condition, q.val ∈ U ∧ ∀ n, t.forces q n (f n)) ∧
      ∀ f : ℕ → ℕ, (∃ t ∈ M, Interprets U t f) →
        ∃ A ∈ U, Homogeneous f A := by sorry

end OMA.S_mo_93081_c2
