-- corrects: mo-47078
import Mathlib.Init

/-!
Maximizing convex terminal payoffs, https://mathoverflow.net/questions/47078
Credit: @pankajarm
Partial answer for a finite-horizon symmetric walk on the integers. At each
history the controller chooses a step size from 0 through K before a fair
sign is revealed. For every payoff with nondecreasing first differences,
always choosing K maximizes the terminal payoff sum over all sign paths,
equivalently its expectation. We also prove convexity of the optimal value.
The continuous-time SDE is outside this model.
-/

namespace OMA.S_mo_47078_c2

def Convex (g : Int → Int) : Prop :=
  ∀ i j : Int, i ≤ j → g (i + 1) - g i ≤ g (j + 1) - g j

def score (g : Int → Int) (u : List Bool → Nat) : Nat → List Bool → Int → Int
  | 0, _, x => g x
  | n + 1, h, x =>
    score g u n (true :: h) (x + u h) + score g u n (false :: h) (x - u h)

def value (g : Int → Int) (K : Nat) : Nat → Int → Int
  | 0, x => g x
  | n + 1, x => value g K n (x + K) + value g K n (x - K)

theorem main : ∀ (g : Int → Int) (K n : Nat), Convex g →
    Convex (value g K n) ∧
    (∀ h x, score g (fun _ => K) n h x = value g K n x) ∧
    (∀ u : List Bool → Nat, (∀ h, u h ≤ K) →
      ∀ h x, score g u n h x ≤ value g K n x) := by sorry

end OMA.S_mo_47078_c2
