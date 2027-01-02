-- corrects: mo-159344
import Mathlib

/-!
MathOverflow 159344. A general membership-certificate method for finite simple graphs.
Represent vertices by consecutive numbers. Allow arbitrary relabeling, deletion
of vertices or edges, and contraction of edges with loops discarded.
A query may concern any graph, including a known member much larger than F.
The theorem characterizes exactly when the answers force F to be an excluded
minor, and gives a finite query set working uniformly for every class.
-/
namespace OMA.S_mo_159344_c2

abbrev Graph := Σ n : ℕ, SimpleGraph (Fin n)

inductive Step : Graph → Graph → Prop where
  | rename (A B : Graph) (e : A.2 ≃g B.2) : Step A B
  | vertex (A B : Graph) (v : Fin A.1) (e : Fin B.1 ≃ {x : Fin A.1 // x ≠ v})
      (h : ∀ x y, B.2.Adj x y ↔ A.2.Adj (e x) (e y)) : Step A B
  | edge (A B : Graph) (u v : Fin A.1) (a : A.2.Adj u v) (e : Fin B.1 ≃ Fin A.1)
      (h : ∀ x y, B.2.Adj x y ↔ A.2.Adj (e x) (e y) ∧
        ¬(e x = u ∧ e y = v) ∧ ¬(e x = v ∧ e y = u)) : Step A B
  | contract (A B : Graph) (u v : Fin A.1) (a : A.2.Adj u v) (f : Fin A.1 → Fin B.1)
      (surj : Function.Surjective f)
      (fiber : ∀ x y, f x = f y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
      (h : ∀ p q, B.2.Adj p q ↔ p ≠ q ∧ ∃ x y, f x = p ∧ f y = q ∧ A.2.Adj x y) :
      Step A B

def Minor (X Y : Graph) := Relation.ReflTransGen Step Y X
def Proper (X Y : Graph) := Minor X Y ∧ ¬ Minor Y X
def ClosedClass (C : Graph → Prop) := ∀ X Y, Minor X Y → C Y → C X
def Excluded (C : Graph → Prop) (F : Graph) :=
  ¬ C F ∧ ∀ X, Proper X F → C X

def Forces (C : Graph → Prop) (Q : Set Graph) (F : Graph) :=
  ∀ D : Graph → Prop, ClosedClass D → (∀ X ∈ Q, C X ↔ D X) → Excluded D F

theorem main : ∀ F : Graph,
    (∀ C : Graph → Prop, ClosedClass C → ∀ Q : Set Graph,
      Forces C Q F ↔
        (∃ N ∈ Q, ¬ C N ∧ Minor N F) ∧
        (∀ X, Proper X F → ∃ P ∈ Q, C P ∧ Minor X P)) ∧
    (∃ Q : Set Graph, Q.Finite ∧ (∀ X ∈ Q, Minor X F) ∧
      ∀ C : Graph → Prop, ClosedClass C → (Excluded C F ↔ Forces C Q F)) := by sorry

end OMA.S_mo_159344_c2
