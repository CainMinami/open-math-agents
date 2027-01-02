-- corrects: mo-103888
import Mathlib

namespace OMA.S_mo_103888_c2

/-! Index the input list by its initial blocks of 100. Reassignment is unrestricted.
The two objectives differ: use within for proximity and cut for the stated
edge-cut problem. Ordered pairs count each symmetric edge twice.
The exhaustive algorithm takes a score comparator so that it can also run
with exact rational data without requiring executable real arithmetic. -/

abbrev GroupId := Fin 17
abbrev PointId := GroupId × Fin 100
abbrev Assignment := PointId → GroupId

def balanced (a : Assignment) : Prop :=
  ∀ g : GroupId, (Finset.univ.filter fun i => a i = g).card = 100

instance (a : Assignment) : Decidable (balanced a) := by
  unfold balanced
  infer_instance

def within (w : PointId → PointId → ℝ) (a : Assignment) : ℝ :=
  ∑ i, ∑ j, if a i = a j then w i j else 0

def cut (w : PointId → PointId → ℝ) (a : Assignment) : ℝ :=
  ∑ i, ∑ j, if a i = a j then 0 else w i j

def step (le : Assignment → Assignment → Bool) (a b : Assignment) : Assignment :=
  if balanced b then (if le b a then b else a) else a

def points : List PointId :=
  (List.finRange 17).flatMap fun g => (List.finRange 100).map fun i => (g, i)

def enumerate : List PointId → List Assignment
  | [] => [Prod.fst]
  | i :: xs => (enumerate xs).flatMap fun a =>
      (List.finRange 17).map fun g => Function.update a i g

def solve (le : Assignment → Assignment → Bool) : Assignment :=
  (enumerate points).foldl (step le) Prod.fst

def optimal (cost : Assignment → ℝ) (a : Assignment) : Prop :=
  balanced a ∧ ∀ b, balanced b → cost a ≤ cost b

theorem main :
    ∀ (w : PointId → PointId → ℝ) (cost : Assignment → ℝ),
      (cost = within w ∨ cost = cut w) →
      optimal cost (solve fun a b => decide (cost a ≤ cost b)) := by sorry

end OMA.S_mo_103888_c2
