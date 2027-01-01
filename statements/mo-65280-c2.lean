-- corrects: mo-65280
import Mathlib

/-!
MathOverflow 65280 asks for an analogue of the positive braid section.
Use the standard interval generators, with length measured in these generators.
The section lifts the unique shortlex normal word (ordered by left then right
endpoint). The second assertion explains why the tie-breaking matters.
-/
namespace OMA.S_mo_65280_c2

abbrev Seg (n : ℕ) := {p : Fin n ×ₗ Fin n // (ofLex p).1 < (ofLex p).2}

variable {n : ℕ}

def lo (i : Seg n) := (ofLex i.val).1
def hi (i : Seg n) := (ofLex i.val).2

def Apart (i j : Seg n) : Prop := hi i < lo j ∨ hi j < lo i

def Mirror (i j k : Seg n) : Prop :=
  lo i ≤ lo j ∧ hi j ≤ hi i ∧
  (lo k).val + (hi j).val = (lo i).val + (hi i).val ∧
  (hi k).val + (lo j).val = (lo i).val + (hi i).val

open FreeGroup in
def rels (n : ℕ) : Set (FreeGroup (Seg n)) :=
  {r | (∃ i, r = of i * of i) ∨
    (∃ i j, Apart i j ∧ r = of i * of j * (of j * of i)⁻¹) ∨
    (∃ i j k, Mirror i j k ∧ r = of i * of j * (of k * of i)⁻¹)}

abbrev J (n : ℕ) := PresentedGroup (rels n)

def liftWord (w : List (Seg n)) : J n := (w.map PresentedGroup.of).prod

def Projects (π : J n →* Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : Seg n) (x : Fin n), (π (PresentedGroup.of i) x).val =
    if lo i ≤ x ∧ x ≤ hi i then (lo i).val + (hi i).val - x.val else x.val

def Normal (π : J n →* Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin n))
    (w : List (Seg n)) : Prop :=
  π (liftWord w) = σ ∧ ∀ v, π (liftWord v) = σ → ¬ List.Shortlex (· < ·) v w

theorem main :
    (∀ n : ℕ, ∃ (π : J n →* Equiv.Perm (Fin n)) (s : Equiv.Perm (Fin n) → J n),
      Projects π ∧ Function.RightInverse s π ∧
      ∀ σ, (∃! w, Normal π σ w) ∧ ∀ w, Normal π σ w → s σ = liftWord w) ∧
    (∀ π : J 3 →* Equiv.Perm (Fin 3), Projects π →
      ∃ u v : List (Seg 3), π (liftWord u) = π (liftWord v) ∧
        u.length = v.length ∧
        (∀ w, π (liftWord w) = π (liftWord u) → u.length ≤ w.length) ∧
        liftWord u ≠ liftWord v) := by sorry

end OMA.S_mo_65280_c2
