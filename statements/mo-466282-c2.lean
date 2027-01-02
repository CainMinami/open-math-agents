-- corrects: mo-466282
import Mathlib

/-!
# Joint ranks from discrete convex minimization

https://mathoverflow.net/questions/466282

A source of joint ranks is the infimal convolution of two discrete convex
costs. Split n units between two activities with marginal costs f and g
(indexed from 1). Among minimum-cost splits choose the one using fewer
units of the second activity. The two coordinates of the optimizer then
trace the stable merge, so the ranks are exactly the budgets at which
each coordinate reaches a new level. For the specific costs in the
question the second coordinate reaches j at j + floor(j(j+1)/6), giving
OEIS A186355. Index zero of each marginal cost function is unused.
-/

namespace OMA.S_mo_466282_c2

def cost (f g : ℕ → ℕ) (a b : ℕ) : ℕ :=
  (∑ i ∈ Finset.range a, f (i + 1)) + ∑ j ∈ Finset.range b, g (j + 1)

def Optimal (f g : ℕ → ℕ) (n a b : ℕ) : Prop :=
  a + b = n ∧ ∀ x y : ℕ, x + y = n →
    cost f g a b ≤ cost f g x y ∧ (cost f g a b = cost f g x y → b ≤ y)

def linearCost (i : ℕ) := 3 * i
def triangular (j : ℕ) := j * (j + 1) / 2

theorem main :
    (∀ f g : ℕ → ℕ, StrictMono f → StrictMono g →
      ∃ A B : ℕ → ℕ, (∀ n, Optimal f g n (A n) (B n)) ∧
        ∀ n, (A (n+1), B (n+1)) =
          if f (A n + 1) ≤ g (B n + 1) then (A n + 1, B n)
          else (A n, B n + 1)) ∧
    (∀ n a b : ℕ, Optimal linearCost triangular n a b ↔
      a + b = n ∧ ∀ j : ℕ, 0 < j → (j ≤ b ↔ j + j * (j + 1) / 6 ≤ n)) := by
  sorry

end OMA.S_mo_466282_c2
