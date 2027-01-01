-- corrects: mo-508235
import Mathlib

namespace OMA.S_mo_508235_c2

/-!
MathOverflow 508235.  Turns start at zero.  Bob can force termination by
turn ω, even with a fixed sequence of guesses before ω.  Conversely, for
any strategy on finite histories a single secret allows the game to
continue at every finite history.
-/

def agrees (f g : ℤ ≃ ℤ) (n : ℤ) : Set ℤ :=
  {x | f (x + n) = g x}

noncomputable def c (f g : ℤ ≃ ℤ) (n : ℤ) : ℕ∞ :=
  (agrees f g n).encard

/-- No uniform finite bound, including when one agreement set is infinite. -/
def ends (f g : ℤ ≃ ℤ) : Prop :=
  ¬ ∃ B : ℕ, ∀ n : ℤ, c f g n ≤ B

/-- Alice may choose any maximizing shift on a nonterminal turn. -/
def legal (f g : ℤ ≃ ℤ) (r : ℤ) : Prop :=
  ¬ ends f g ∧ ∀ n : ℤ, c f g n ≤ c f g r

/-- The final guess at ω depends only on the entire sequence of replies.
A strategy before ω may use the list of all replies received so far. -/
theorem main :
    (∃ (guesses : ℕ → (ℤ ≃ ℤ)) (finish : (ℕ → ℤ) → (ℤ ≃ ℤ)),
      ∀ f : ℤ ≃ ℤ, (∃ i : ℕ, ends f (guesses i)) ∨
        (∀ replies : ℕ → ℤ, (∀ i : ℕ, legal f (guesses i) (replies i)) →
          ends f (finish replies))) ∧
    (∀ strategy : List ℤ → (ℤ ≃ ℤ), ∃ f : ℤ ≃ ℤ,
      ∀ history : List ℤ, ∃ r : ℤ, legal f (strategy history) r) := by
  sorry

end OMA.S_mo_508235_c2
