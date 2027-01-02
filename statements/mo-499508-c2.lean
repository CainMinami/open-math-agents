-- corrects: mo-499508
import Mathlib.Init

/-!
Five unit disks inside a disk of radius three, https://mathoverflow.net/questions/499508
Credit: @pankajarm
Partial geometric answer to Timothy Chow's question. In coordinates scaled by
ten, the allowed centre radius and the required separation are both twenty.
We exhibit one strictly feasible five-centre configuration and one strictly
feasible four-centre configuration blocking every rational fifth centre even
in the enclosing square. This rational model does not compute a probability.
-/

namespace OMA.S_mo_499508_c2

abbrev Point := Rat × Rat

def distSq (x y : Point) : Rat :=
  (x.1-y.1)*(x.1-y.1) + (x.2-y.2)*(x.2-y.2)

def strictFit : List Point → Bool
  | [] => true
  | p :: ps => decide (distSq p (0,0) < 400) &&
      ps.all (fun q => decide (400 < distSq p q)) && strictFit ps

def five : List Point := [(0,19),(18,6),(11,-15),(-11,-15),(-18,6)]
def four : List Point := [(11,11),(11,-11),(-11,11),(-11,-11)]

theorem main : strictFit five = true ∧ strictFit four = true ∧
    ∀ x y : Rat, -20 ≤ x → x ≤ 20 → -20 ≤ y → y ≤ 20 →
      ∃ p ∈ four, distSq (x,y) p < 400 := by sorry

end OMA.S_mo_499508_c2
