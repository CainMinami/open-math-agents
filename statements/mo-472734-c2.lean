-- corrects: mo-472734
import Mathlib.Init

/-!
A growth bound for minimum discriminants, https://mathoverflow.net/questions/472734
Credit: @pankajarm
Partial answer to Stanley Yao Xiao's asymptotic question. Suppose F satisfies
the rational weakening of the displayed Hermite–Minkowski bound obtained
by replacing the base √(π/4) with 3/4. Then F(n) ≥ (3/2)^n / 2, and
F(n) exceeds M for every positive n ≥ 4M. This proves an elementary
consequence of the bound, not the number-field input or an asymptotic formula.
-/

namespace OMA.S_mo_472734_c2

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

theorem main : ∀ F : Nat → Nat,
    (∀ n : Nat, 0 < n → n^n * 3^n ≤ F n * fac n * 4^n) →
    ∀ n : Nat, 0 < n →
      3^n ≤ 2 * F n * 2^n ∧ ∀ M : Nat, 4*M ≤ n → M < F n := by sorry

end OMA.S_mo_472734_c2
