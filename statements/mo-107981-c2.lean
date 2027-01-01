-- corrects: mo-107981
import Mathlib

/-!
For the Bernoulli walk starting at zero with up probability p and down
probability q, the larger root is the reciprocal of the first-passage
generating function to -1. At s = 1 only finite hitting times count.

Source: https://mathoverflow.net/questions/107981
-/
namespace OMA.S_mo_107981_c2

noncomputable section

/-- Expected discounted reward for reaching the target within the remaining
number of steps, indexed by current distance above the target. Stop immediately
at distance zero. Each new step costs a factor s and branches down or up. -/
def hit (p q s : ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | _ + 1, 0 => 1
  | t + 1, d + 1 => s * (q * hit p q s t d + p * hit p q s t (d + 2))

/-- Increasing horizon limit, with zero reward on paths never hitting. -/
def G (p q s : ℝ) (d : ℕ) : ℝ := ⨆ t : ℕ, hit p q s t d

theorem main : ∀ p q s : ℝ, 0 ≤ p → 0 < q → p + q = 1 → 0 < s → s ≤ 1 →
    (1 + Real.sqrt (1 - 4*p*q*s^2)) / (2*q*s) = (G p q s 1)⁻¹ := by sorry

end
end OMA.S_mo_107981_c2
