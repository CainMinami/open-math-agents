-- corrects: mo-299522
import Mathlib

/-!
MathOverflow 299522. Store each undirected edge once, smaller endpoint first.
At vertex i, count each triangle by its unique ordered pair j < k of other vertices.
The search is exhaustive and makes no efficiency claim.
-/

namespace OMA.S_mo_299522_c2

abbrev Graph (n : ℕ) := Finset (Fin n × Fin n)

def possibleEdges (n : ℕ) : Graph n :=
  Finset.univ.filter fun e => e.1 < e.2

def triangleCount {n : ℕ} (G : Graph n) (i : Fin n) : ℕ :=
  ((possibleEdges n).filter fun e =>
    i ≠ e.1 ∧ i ≠ e.2 ∧ e ∈ G ∧
    (min i e.1, max i e.1) ∈ G ∧ (min i e.2, max i e.2) ∈ G).card

def Matches {n : ℕ} (m : ℕ) (T : Fin n → ℤ) (G : Graph n) : Prop :=
  G ⊆ possibleEdges n ∧ G.card = m ∧ ∀ i, (triangleCount G i : ℤ) = T i

instance {n : ℕ} (m : ℕ) (T : Fin n → ℤ) (G : Graph n) :
    Decidable (Matches m T G) := by
  unfold Matches
  infer_instance

def candidates (n : ℕ) : List (Graph n) :=
  ((List.finRange n).product (List.finRange n) |>.filter
    (fun e => decide (e.1 < e.2))).sublists.map List.toFinset

def construct (n m : ℕ) (T : Fin n → ℤ) : Option (Graph n) :=
  (candidates n).find? fun G => decide (Matches m T G)

theorem main : ∀ (n m : ℕ) (T : Fin n → ℤ),
    (∀ G, construct n m T = some G → Matches m T G) ∧
    (construct n m T = none ↔ ¬ ∃ G, Matches m T G) := by sorry

end OMA.S_mo_299522_c2
