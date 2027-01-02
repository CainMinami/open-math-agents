-- corrects: mo-58586
import Mathlib

/-!
https://mathoverflow.net/questions/58586
Exact real arithmetic search. The two halves of a state are z and Mz+q.
Each elimination either sets a parameter to zero or projects along its
direction onto one of the coordinate hyperplanes. The bound counts leaves.
-/
namespace OMA.S_mo_58586_c2
open Matrix
noncomputable section
variable {n : ℕ}
abbrev X (n : ℕ) := Fin n → ℝ
abbrev J (n : ℕ) := Fin n ⊕ Fin n
abbrev Y (n : ℕ) := J n → ℝ

def band (i : Fin n) : Finset (Fin n) :=
  {i} ∪ (Finset.univ.filter fun j =>
    j.val + 1 = i.val ∨ i.val + 1 = j.val)

def start (M : Matrix (Fin n) (Fin n) ℝ) (q x : X n) : Y n :=
  Sum.elim x fun i => (∑ j ∈ band i, M i j * x j) + q i

def unitVec (i : Fin n) : X n := fun k => if k = i then 1 else 0

def pivot (F : X n → Y n) (i : Fin n) (j : J n) (x : X n) : Y n :=
  let d := F (unitVec i) - F 0
  F x - (F x j / d j) • d

def leaves (F : X n → Y n) : List (Fin n) → List (Y n)
  | [] => [F 0]
  | i :: l => leaves F l ++ (Finset.univ : Finset (J n)).toList.flatMap
      (fun j => leaves (pivot F i j) l)

def good (y : Y n) : Prop :=
  (∀ j, 0 ≤ y j) ∧ ∀ i, y (.inl i) * y (.inr i) = 0

def solve (M : Matrix (Fin n) (Fin n) ℝ) (q : X n) : List (X n) :=
  let ys := leaves (start M q) (List.finRange n)
  (ys.filter (fun y => decide ((∀ j, 0 ≤ y j) ∧
    ∀ i : Fin n, y (.inl i) * y (.inr i) = 0))).map (fun y i => y (.inl i))

def lcp (M : Matrix (Fin n) (Fin n) ℝ) (q z : X n) : Prop :=
  0 ≤ z ∧ 0 ≤ M *ᵥ z + q ∧ z ⬝ᵥ (M *ᵥ z + q) = 0

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (q : X n),
    M.PosSemidef →
    (∀ i j, i.val + 1 < j.val ∨ j.val + 1 < i.val → M i j = 0) →
    (leaves (start M q) (List.finRange n)).length = (1 + 2*n)^n ∧
    (∀ z ∈ solve M q, lcp M q z) ∧
    (solve M q ≠ [] ↔ ∃ z, lcp M q z) ∧
    (∀ z ∈ solve M q, ∀ w, lcp M q w → M *ᵥ z + q = M *ᵥ w + q) := by sorry

end
end OMA.S_mo_58586_c2
