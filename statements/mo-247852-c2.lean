-- corrects: mo-247852
import Mathlib

/-!
MathOverflow 247852. A current vertex is a label in the image of f.
The endpoints of each surviving edge are its original endpoints mapped by f.
The line graph uses edge IDs, preserving parallel edges. Its diagonal is
irrelevant since elimination explicitly counts the pivot in its closed bag.

For nonempty edge sets without nullary edges this identifies the optimum
with one plus line graph treewidth (the elimination-order characterization).
Thus one can use a treewidth solver on the intersection matrix and cluster
the endpoints of each still present pivot, then merge isolated vertices.
-/
namespace OMA.S_mo_247852_c2

variable {n m : ℕ}
abbrev Edges (m : ℕ) := Finset (Fin m)
abbrev Graph (m : ℕ) := Fin m → Fin m → Prop

def line (g : Fin m → Finset (Fin n)) (f : Fin n → Fin n) : Graph m :=
  fun i j => ∃ x ∈ g i, ∃ y ∈ g j, f x = f y

def merge (f : Fin n → Fin n) (C : Finset (Fin n)) (r : Fin n) :=
  fun x => if f x ∈ C then r else f x

def incident (g : Fin m → Finset (Fin n)) (f : Fin n → Fin n)
    (C : Finset (Fin n)) (S : Edges m) :=
  S.filter fun i => ∃ x ∈ g i, f x ∈ C

def remain (g : Fin m → Finset (Fin n)) (f : Fin n → Fin n)
    (C : Finset (Fin n)) (S : Edges m) :=
  S.filter fun i => ¬ ((g i).Nonempty ∧ ∀ x ∈ g i, f x ∈ C)

inductive Red (g : Fin m → Finset (Fin n)) (k : ℕ) :
    (Fin n → Fin n) → Edges m → Prop where
  | point {f} : (∀ x y, f x = f y) → Red g k f ∅
  | step {f S C r} : r ∈ C → C ⊆ Finset.univ.image f →
      (incident g f C S).card ≤ k →
      Red g k (merge f C r) (remain g f C S) → Red g k f S

def fill (A : Graph m) (e : Fin m) : Graph m :=
  fun i j => A i j ∨ (A e i ∧ A e j)

noncomputable def bag (A : Graph m) (S : Edges m) (e : Fin m) := by
  classical
  exact S.filter fun j => j = e ∨ A e j

/-- Eliminate a vertex, making its remaining neighbors a clique. -/
inductive Elim (k : ℕ) : Graph m → Edges m → Prop where
  | empty {A} : Elim k A ∅
  | pivot {A S e} : e ∈ S → (bag A S e).card ≤ k →
      Elim k (fill A e) (S.erase e) → Elim k A S

theorem main : ∀ {n m : ℕ}, 0 < n → ∀ (g : Fin m → Finset (Fin n)) (k : ℕ),
    Red g k id Finset.univ ↔
    (∀ i, (g i).Nonempty) ∧ Elim k (line g id) Finset.univ := by sorry

end OMA.S_mo_247852_c2
