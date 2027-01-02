-- corrects: mo-61905
import Mathlib

/-!
MathOverflow 61905 asks for minimal or approximately minimal dances with an
initial distance cutoff. A frame maps each dancer to their position. The list
stores frames newest first, with the initial identity frame implicit.
We give uniform bounds and a factor 16 approximation for every radius.
-/
namespace OMA.S_mo_61905_c2

abbrev Frame (n : ℕ) := Equiv.Perm (Fin n)

def current {n : ℕ} : List (Frame n) → Frame n
  | [] => 1
  | p :: _ => p

def travel {n : ℕ} (i : Fin n) : List (Frame n) → ℕ
  | [] => 0
  | p :: L => Nat.dist (p i).val (current L i).val + travel i L

def cost {n : ℕ} (L : List (Frame n)) := ∑ i, travel i L

def meet {n : ℕ} (L : List (Frame n)) (i j : Fin n) : Prop :=
  ∃ p ∈ (1 : Frame n) :: L, Nat.dist (p i).val (p j).val = 1

def feasible {n : ℕ} (r : ℕ) (L : List (Frame n)) : Prop :=
  ∀ i j : Fin n, i < j → j.val - i.val ≤ r → meet L i j

theorem main : ∀ n r : ℕ, ∃ L : List (Frame n), feasible r L ∧
    cost L ≤ 4 * (n - 1) * (min r (n - 1) - 1) ∧
    ∀ D : List (Frame n), feasible r D →
      (n - 1) * (min r (n - 1) - 1) ≤ 4 * cost D ∧ cost L ≤ 16 * cost D := by sorry

end OMA.S_mo_61905_c2
