-- corrects: mse-2271294
import Mathlib

/-!
Dynamic programming alternative from https://math.stackexchange.com/questions/2271294.

Customers are distinct stops, with the Option value none representing a separate depot.
For pickup and delivery take V = Fin n × Bool and require each false stop
before its corresponding true stop. Arbitrary real edge costs include
Euclidean distances. A state records remaining stops and current location.
Layer k supplies values for states with k remaining stops, so each layer
can be tabulated from its predecessor. Infinity denotes infeasibility.
-/
namespace OMA.S_mse_2271294_c2

variable {V : Type} [DecidableEq V]

def cost (D : Option V → Option V → ℝ) : Option V → List V → ℝ
  | x, [] => D x none
  | x, y :: ys => D x (some y) + cost D (some y) ys

def feasible (P : V → V → Prop) (S : Finset V) (xs : List V) : Prop :=
  xs.Nodup ∧ xs.toFinset = S ∧ xs.Pairwise (fun a b => ¬ P b a)

noncomputable def dp (D : Option V → Option V → ℝ) (P : V → V → Prop)
    [DecidableRel P] : ℕ → Option V → Finset V → WithTop ℝ
  | 0, x, _ => ↑(D x none)
  | k+1, x, S =>
    (S.filter fun y => ∀ z ∈ S, ¬ P z y).inf fun y =>
      ↑(D x (some y)) + dp D P k (some y) (S.erase y)

theorem main : ∀ {V : Type} [DecidableEq V] (D : Option V → Option V → ℝ)
    (P : V → V → Prop) [DecidableRel P], (∀ v, ¬ P v v) →
    ∀ (S : Finset V) (B : ℝ), dp D P S.card none S ≤ ↑B ↔
      ∃ xs, feasible P S xs ∧ cost D none xs ≤ B := by sorry

end OMA.S_mse_2271294_c2
