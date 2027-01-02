-- corrects: mo-84505
import Mathlib

/-! MathOverflow 84505. A combinatorial criterion for the entire family:
connectivity of the graph of feasible single-row replacements.
The increasing embeddings list each minor in the inherited index order. -/
namespace OMA.S_mo_84505_c2

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

structure Minor (n : ℕ) where
  size : ℕ
  rows : Fin size ↪o Fin n
  cols : Fin size ↪o Fin n
  disjoint : Disjoint (Set.range rows) (Set.range cols)
  sign : Fin 2

def signs {n k : ℕ} (m : Fin k → Minor n) (A : Mat n) : Prop :=
  ∀ i, (-1 : ℝ) ^ (m i).sign.val *
    (A.submatrix (m i).rows (m i).cols).det < 0

def region {n k : ℕ} (m : Fin k → Minor n) : Set (Mat n) :=
  {A | (∀ i j, A i j ≤ 0) ∧ signs m A}

def step {n : ℕ} (S : Set (Mat n)) (A B : Mat n) : Prop :=
  A ∈ S ∧ B ∈ S ∧ ∃ r, ∀ i, i ≠ r → A i = B i

theorem main : ∀ (n k : ℕ) (m : Fin k → Minor n),
    IsPathConnected (region m) ↔
    (region m).Nonempty ∧ ∀ A ∈ region m, ∀ B ∈ region m,
      Relation.ReflTransGen (step (region m)) A B := by sorry

end OMA.S_mo_84505_c2
