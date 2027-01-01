-- corrects: mo-488756
import Mathlib

/-!
MathOverflow 488756, Yu-Fu Shen. A sorting policy assigns distinct natural
positions (gaps allowed) to distinct unordered pairs, respecting strict
weight comparisons. Only the order on the current finite set matters.
The question leaves ties unspecified. We distinguish a fixed order from
a deterministic policy that can use the current set to resolve ties.
-/
namespace OMA.S_mo_488756_c2

variable {α β : Type} [DecidableEq α]

def Sorts [LinearOrder β] (w : α → α → β)
    (r : Finset α → α → α → ℕ) : Prop :=
  ∀ s, ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
    r s x y = r s y x ∧
    ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      (w x y < w a b → r s x y < r s a b) ∧
      (r s x y = r s a b → (x = a ∧ y = b) ∨ (x = b ∧ y = a))

/-- The index occurs |s|-1 times in the prefix iff all |s|-1 incident
pairs precede every nonincident pair. -/
def FullCount (r : Finset α → α → α → ℕ) (s : Finset α) (v : α) : Prop :=
  v ∈ s ∧ ∀ x ∈ s, x ≠ v → ∀ a ∈ s, a ≠ v → ∀ b ∈ s, b ≠ v →
    a ≠ b → r s v x < r s a b

/-- With at most two vertices either endpoint choice finishes.
Above two, a full-count mode is unique for any valid sort. -/
noncomputable def Fragmented (r : Finset α → α → α → ℕ) (s : Finset α) : Prop := by
  classical
  exact if s.card ≤ 2 then True else
    if h : ∃ v, FullCount r s v then Fragmented r (s.erase h.choose) else False
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem h.choose_spec.1

def Preserves (r : Finset α → α → α → ℕ) : Prop :=
  ∀ s, ∀ a ∉ s, ¬ Fragmented r s → ¬ Fragmented r (insert a s)

theorem main :
    (∀ {α β : Type} [DecidableEq α] [LinearOrder β],
      ∀ (w : α → α → β), (∀ x y, w x y = w y x) →
      ∀ r, Sorts w r →
      (∀ s t : Finset α, t ⊆ s → ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
        ∀ a ∈ t, ∀ b ∈ t, a ≠ b → r s x y < r s a b → r t x y < r t a b) →
      Preserves r) ∧
    (∃ (w : Fin 5 → Fin 5 → ℕ), (∀ x y, w x y = w y x) ∧
      ∃ r, Sorts w r ∧ ¬ Preserves r) := by sorry

end OMA.S_mo_488756_c2
