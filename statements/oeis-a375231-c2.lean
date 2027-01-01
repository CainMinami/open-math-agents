-- corrects: oeis-a375231
import Mathlib
/-! 按 https://oeis.org/A375231 的永久量猜想修正交错下标，补回数据中缺失的 a(2) = 2。 -/
namespace OMA.S_oeis_a375231_c2
open Finset

def balanced (n : ℕ) : ℕ := ∑ k ∈ range (n+1), (n.descFactorial k)^2

def adjacent : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1)*(n+2)*adjacent n+1

def a (n : ℕ) : ℕ :=
  if n%2=0 then balanced (n/2) else adjacent (n/2)

def checker (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => if i=j ∨ (i.val+j.val)%2=1 then 1 else 0

theorem main : ∀ n, a n=(checker n).permanent := by
  sorry

end OMA.S_oeis_a375231_c2
