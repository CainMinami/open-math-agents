-- corrects: oeis-a160848
import Mathlib

/-!
OEIS A160848, Colin Barker's two conjectures. Coordinates start at zero.
Each non-axis line is oriented rightwards. Reflect the rows for a falling
line (the Bool records this reflection). Its primitive step (x,y) joins
consecutive lattice points by coprimality. Encode the line by that step
and the penultimate point p in the grid. Exactly p and p+(x,y) must fit
from p onwards, so exclude p for which p+2(x,y) also fits. Convexity
ensures each line with at least two grid points has exactly one such pair.
Vertical and horizontal lines are indexed by column and row respectively.
-/
namespace OMA.S_oeis_a160848_c2
open PowerSeries Finset

def placements (n x y : ℕ) : Finset (ℕ × ℕ) :=
  range (n-x) ×ˢ range (8-y)

def ends (n x y : ℕ) : Finset (ℕ × ℕ) :=
  if 0 < x ∧ Nat.Coprime y x then
    placements n x y \ placements n (2*x) (2*y)
  else ∅

def sloping (n : ℕ) :=
  (univ : Finset Bool) ×ˢ
    (univ : Finset (Fin 7)).sigma fun i =>
      (range n).sigma fun x => ends n x (i.val+1)

def a (n : ℕ) : ℤ :=
  (range n).card + (if 2 ≤ n then (range 8).card else 0 : ℕ) + (sloping n).card

theorem main :
    mk a * ((1-X)^3*(1+X)*(1-X+X^2)*(1+X^2)*(1+X+X^2)*(1+X+X^2+X^3+X^4)*(1+X+X^2+X^3+X^4+X^5+X^6)) = X*(1 + 66*X + 132*X^2 + 304*X^3 + 492*X^4 + 771*X^5 + 1003*X^6 + 1273*X^7 + 1390*X^8 + 1480*X^9 + 1374*X^10 + 1241*X^11 + 971*X^12 + 739*X^13 + 476*X^14 + 296*X^15 + 140*X^16 + 74*X^17 + 17*X^18 + 8*X^19 + 8*X^20) ∧
    ∀ n : ℕ, 21 < n → a n = - a (n-2) + a (n-5) + a (n-6) + 2*a (n-7) + a (n-8) + a (n-9) - a (n-11) - a (n-12) - 2*a (n-13) - a (n-14) - a (n-15) + a (n-18) + a (n-20) := by
  sorry
end OMA.S_oeis_a160848_c2
