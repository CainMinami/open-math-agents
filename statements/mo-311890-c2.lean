-- corrects: mo-311890
import Mathlib.Init

/-!
Singularities of a radial NLS soliton, https://mathoverflow.net/questions/311890
Credit: @pankajarm
Background for Itai Bar-Natan's question. At a putative nonzero pole of
order m and leading coefficient c, balance of Q″ and 2Q^p requires
mp = m+2 and m(m+1)+2c^(p−1) = 0. We classify these equations for integer
p ≥ 2 and Gaussian rational c. Only double poles with c = −3 for p = 2
and simple poles with c = ±i for p = 3 pass this test. We do not derive
the balance from analytic hypotheses, prove existence, or locate poles.
-/

namespace OMA.S_mo_311890_c2

def cpow (c : Rat × Rat) : Nat → Rat × Rat
  | 0 => (1,0)
  | k + 1 => let z := cpow c k
             (z.1 * c.1 - z.2 * c.2, z.1 * c.2 + z.2 * c.1)

def balance (p m : Nat) (c : Rat × Rat) : Prop :=
  m * p = m + 2 ∧
  ((m * (m + 1) : Nat) : Rat) + 2 * (cpow c (p - 1)).1 = 0 ∧
  (cpow c (p - 1)).2 = 0

theorem main : ∀ (p m : Nat) (c : Rat × Rat), 2 ≤ p → 1 ≤ m →
    (balance p m c ↔
      (p = 2 ∧ m = 2 ∧ c = (-3, 0)) ∨
      (p = 3 ∧ m = 1 ∧ (c = (0, 1) ∨ c = (0, -1)))) := by sorry

end OMA.S_mo_311890_c2
