-- corrects: mo-194034
import Mathlib.Init

/-!
A mass-balance condition for the radial flow, https://mathoverflow.net/questions/194034
Credit: @pankajarm
Background for Slm2004's conservation claim. In rational annular balance
data let m and d be the cell masses and their rates, F the interface flux
r (log u)′, and s the boundary square root. Under the integrated cell equations
and boundary fluxes the total rate is 2(ks−1)(1−2M), hence vanishes exactly
when ks = 1 or M = 1/2. PDE existence and the analytic derivation of the cell equations are outside this result.
-/

namespace OMA.S_mo_194034_c2

def total (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => total f n + f n

theorem main : ∀ (k s : Rat), 0 < k → 0 < s →
    ∀ (n : Nat), 0 < n → ∀ (m d F : Nat → Rat),
      F 0 = 0 → F n = 2 * (k*s-1) →
      (∀ i < n, d i = F (i+1) - F i - 4*(k*s-1)*m i) →
      total d n = 2*(k*s-1)*(1-2*total m n) ∧
      (total d n = 0 ↔ k*s = 1 ∨ 2*total m n = 1) := by sorry

end OMA.S_mo_194034_c2
