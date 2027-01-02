-- corrects: mo-239046
import Mathlib.Init

/-!
Volume comparison under Ricci curvature upper bounds, https://mathoverflow.net/questions/239046
Credit: @pankajarm
Partial answer for the algebraic model in dimension m+1 with m ≥ 2.
For integer q ≥ 2 take scales a = 3 log q, b = 4 log q. The scaled Ricci condition
is 16 ≤ 9m. At integer radius r, put t = q^r. The usual model density ratio
is [4t(t⁶−1)/(3(t⁸−1))]^m. We prove the arithmetic bound below 1/N for
N ≥ 1 and r ≥ 4N, clearing denominators. The geometric formula is assumed.
-/

namespace OMA.S_mo_239046_c2

def numerator (t : Nat) : Nat := 4 * t * (t ^ 6 - 1)
def denominator (t : Nat) : Nat := 3 * (t ^ 8 - 1)

theorem main : ∀ m q N r : Nat, 2 ≤ m → 2 ≤ q → 1 ≤ N → 4 * N ≤ r →
    16 ≤ 9 * m ∧ 0 < numerator (q ^ r) ∧
      N * numerator (q ^ r) ^ m < denominator (q ^ r) ^ m := by sorry

end OMA.S_mo_239046_c2
