-- corrects: oeis-a288169
import Mathlib

/-!
# OEIS A288169, positions of ones in A288167

Sources: https://oeis.org/A288169 and https://oeis.org/A288167.
OEIS data are licensed under CC BY-SA 4.0.

Starting at 00, a pass scans from the left and replaces each nonoverlapping
00 by 0010 and each 1 by 000. Other letters are copied. The positions
of the ones in the limiting word are indexed from 1 and counted from 1.
The nth position in the limit is the eventual nth position in these finite
words. The conjecture gives two strict bounds on a real quotient for every
positive index. We characterize equality at the upper endpoint for all indices.
-/

namespace OMA.S_oeis_a288169_c2

open Filter Topology

def step : List Bool → List Bool
  | false :: false :: xs => false :: false :: true :: false :: step xs
  | true :: xs => false :: false :: false :: step xs
  | b :: xs => b :: step xs
  | [] => []

def word : ℕ → List Bool
  | 0 => [false, false]
  | t + 1 => step (word t)

def places (b : Bool) : ℕ → List Bool → List ℕ
  | _, [] => []
  | p, c :: cs =>
    if c = b then p :: places b (p + 1) cs else places b (p + 1) cs

def isPosition (n p : ℕ) : Prop :=
  ∀ᶠ t : ℕ in atTop, (places true 1 (word t))[n - 1]? = some p

theorem main : ∃ a : ℕ → ℕ, a 1 = 3 ∧
    ∀ n : ℕ, 1 ≤ n → isPosition n (a n) ∧
      -1 < 6 - (a n : ℝ) / n ∧
      (6 - (a n : ℝ) / n < 3 ↔ 1 < n) := by sorry

end OMA.S_oeis_a288169_c2
