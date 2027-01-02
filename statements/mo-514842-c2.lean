-- corrects: mo-514842
import Mathlib.Init

/-!
Optimal equalization in a tower game without boosts, https://mathoverflow.net/questions/514842
Credit: @pankajarm
Partial answer to Daniel Goc. Each pair records a positive rational tower height
and a competing final height. With no events, cutting all towers above a fixed
level t down to t maximizes score at its cost. More generally, any extra score
is at most t² times the extra cost. This compares final allocations only and
does not give an online guarantee when events occur.
-/

namespace OMA.S_mo_514842_c2

abbrev Towers := List (Rat × Rat)

def cap (h t : Rat) : Rat := if h ≤ t then h else t

def score (f : Rat → Rat → Rat) : Towers → Rat
  | [] => 0
  | (h,y) :: xs => (h - f h y) + score f xs

def cost (f : Rat → Rat → Rat) : Towers → Rat
  | [] => 0
  | (h,y) :: xs => (1 / f h y - 1 / h) + cost f xs

def plan (t h _ : Rat) := cap h t
def competitor (_ y : Rat) := y

theorem main : ∀ (t : Rat) (xs : Towers), 0 < t →
    (∀ z ∈ xs, 0 < z.2 ∧ z.2 ≤ z.1) →
    score competitor xs - score (plan t) xs ≤
      t*t*(cost competitor xs - cost (plan t) xs) ∧
    (cost competitor xs ≤ cost (plan t) xs →
      score competitor xs ≤ score (plan t) xs) := by sorry

end OMA.S_mo_514842_c2
