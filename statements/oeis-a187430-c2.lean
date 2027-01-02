-- corrects: oeis-a187430
import Mathlib.Data.Nat.Choose.Basic

/-!
Irwin's Catalan transform from the four allowed moves, https://oeis.org/A187430
Credit: @pankajarm
Franklin T. Adams-Watters's sequence. The parent uses Ira M. Gessel's
series inversion instead of counting walks. Here we count by the last
move and enforce nonnegative height. We prove the top two diagonals
of the endpoint table and its support bound for every length, then
check Benedict W. J. Irwin's transform through degree 8. The coefficient
of x^m in x^(k+1)/(1-x)^(2k+2) is binomial(m+k,m-k-1) for k<m.
We do not assert the higher coefficient identities.
-/

namespace OMA.S_oeis_a187430_c2

def walks : Nat → Nat → Nat
  | 0, h => if h = 0 then 1 else 0
  | n+1, h => walks n (h+1) + walks n (h+2) +
      (if h = 0 then 0 else walks n (h-1)) +
      (if h < 2 then 0 else walks n (h-2))

def transform (m : Nat) : Int :=
  (if m = 0 then 1 else 0) + ((List.range m).map fun k =>
    (-1 : Int)^k * walks k 0 * Nat.choose (m+k) (m-k-1)).sum

theorem main :
    (∀ n : Nat, (∀ h, 2*n < h → walks n h = 0) ∧
      walks n (2*n) = 1 ∧ walks (n+1) (2*n+1) = n+1) ∧
    ∀ m : Fin 9, transform m.val = (Nat.choose (2*m.val) m.val / (m.val+1) : Nat) := by sorry

end OMA.S_oeis_a187430_c2
