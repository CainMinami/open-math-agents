-- corrects: mo-86884
import Mathlib

/-!
[Winner](https://mathoverflow.net/questions/86884), with both hands visible.
Card indices are zero based, so a hand in range n represents a subset of 1 through n.
The table uses actual ranks, with zero for an empty table. The algorithm works
without an upper bound on ranks. In lead mode the first move must be a card
unless the hand is already empty. Ordinary mode allows passing at any time.

The theorem gives the source recurrence and a strategy. At zero the winner
can always play a winning card if both hands are nonempty. Thus after a pass
and at most one answering pass a card must be played under this strategy.
Every card decreases the total hand size, so victory is forced in finite time.
-/
namespace OMA.S_mo_86884_c2

def solve (lead : Bool) (i : ℕ) (A B : Finset ℕ) : Bool :=
  decide (B ≠ ∅) && (decide (A = ∅) ||
    decide (∃ j ∈ A.attach, i < j.val+1 ∧ solve false (j.val+1) B (A.erase j.val) = false) ||
    (if _h : lead = true then false else !solve true 0 B A))
termination_by 2 * (A.card + B.card) + (if lead then 0 else 1)
decreasing_by
  all_goals
    first
    | (have h := Finset.card_erase_lt_of_mem j.property; simp only [↓reduceIte]; omega)
    | (have h := Finset.card_erase_lt_of_mem a.property; simp only [↓reduceIte]; omega)
    | (rw [if_neg _h, if_pos trivial, Nat.add_comm B.card A.card]; omega)

def f := solve false

def cards (i : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  A.filter fun j => i < j+1 ∧ f (j+1) B (A.erase j) = false

theorem main :
    ∀ (i : ℕ) (A B : Finset ℕ),
      (f i A B = true ↔ B ≠ ∅ ∧ ((cards i A B).Nonempty ∨ f 0 B A = false)) ∧
      (f 0 A B = true → A ≠ ∅ → (cards 0 A B).Nonempty) := by sorry

end OMA.S_mo_86884_c2
