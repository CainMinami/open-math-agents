-- corrects: mo-112195
import Mathlib

namespace OMA.S_mo_112195_c2

variable {α : Type} [DecidableEq α] {L : ℕ}

/-- Number of copies of a letter consumed by one word. -/
def cost (w : Fin L → α) (a : α) : ℕ :=
  (Finset.univ.filter fun i => w i = a).card

/-- Zero-one knapsack recurrence indexed by the remaining words and inventory.
Each row uses only the previous row, so equal inventory states can be shared. -/
def best [Fintype α] : List (Fin L → α) → (α → ℕ) → ℕ
  | [], _ => 0
  | w :: ws, m =>
    if ∀ a, cost w a ≤ m a then
      max (best ws m) (best ws (fun a => m a - cost w a) + 1)
    else best ws m

/-- For any enumeration of all ordered words without duplicates, the recurrence
returns the exact maximum under a single shared inventory. -/
theorem main : ∀ (α : Type) [Fintype α] [DecidableEq α] (L : ℕ)
    (m : α → ℕ) (words : List (Fin L → α)), words.Nodup →
    (∀ w, w ∈ words) →
    IsGreatest {k : ℕ | ∃ W : Finset (Fin L → α), W.card = k ∧
      ∀ a, ∑ w ∈ W, cost w a ≤ m a} (best words m) := by sorry

end OMA.S_mo_112195_c2
