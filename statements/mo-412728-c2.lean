-- corrects: mo-412728
import Mathlib

/-!
MathOverflow 412728 (Andrea). Branch on the first outstanding column.
Each eligible row removes every column it hits before the recursive call.
Keep a smallest successful witness. Its cardinality gives the requested minimum.
-/
namespace OMA.S_mo_412728_c2

variable {m n : ℕ}

def best : List (Finset (Fin m)) → Option (Finset (Fin m))
  | [] => none
  | s :: ss =>
    match best ss with
    | none => some s
    | some t => some (if s.card ≤ t.card then s else t)

def search (A : Matrix (Fin m) (Fin n) Bool) :
    ℕ → List (Fin n) → Option (Finset (Fin m))
  | _, [] => some ∅
  | 0, _ :: _ => none
  | k + 1, j :: js =>
    best (((List.finRange m).filter (fun i => A i j)).filterMap fun i =>
      (search A k (js.filter fun l => !(A i l))).map (insert i))

def minimumCover (A : Matrix (Fin m) (Fin n) Bool) :=
  search A n (List.finRange n)

theorem main :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) Bool), m ≠ n →
    (∀ i i', (∑ j, (A i j).toNat) = ∑ j, (A i' j).toNat) →
    (∀ j j', (∑ i, (A i j).toNat) = ∑ i, (A i j').toNat) →
    (match minimumCover A with
     | none => ¬ ∃ s : Finset (Fin m), ∀ j, 0 < ∑ i ∈ s, (A i j).toNat
     | some t => (∀ j, 0 < ∑ i ∈ t, (A i j).toNat) ∧
         ∀ s : Finset (Fin m), (∀ j, 0 < ∑ i ∈ s, (A i j).toNat) → t.card ≤ s.card) := by sorry

end OMA.S_mo_412728_c2
