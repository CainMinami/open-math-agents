-- corrects: oeis-a195673
import Mathlib

/-!
A195673 的初值平移猜想，见 https://oeis.org/A195673 。
采用 https://oeis.org/A053119 的降幂系数显式公式表示 Chebyshev S 多项式。
第 2j 列为 (-1)^j * choose (n-j) j，奇数列为零。
-/

namespace OMA.S_oeis_a195673_c2

open Polynomial

def T (p q : ℤ) : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then p else 0
  | 1, k => if k = 0 then q else 0
  | n + 2, k => T p q (n + 1) k - (if 2 ≤ k then T p q n (k - 2) else 0)

noncomputable def poly (p q : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), C (T p q n k) * X ^ (n - k)

def sCoeff (n k : ℕ) : ℤ :=
  if k % 2 = 0 then (-1) ^ (k / 2) * (Nat.choose (n - k / 2) (k / 2) : ℤ)
  else 0

noncomputable def S (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), C (sCoeff n k) * X ^ (n - k)

theorem main : ∀ (p q : ℤ) (n : ℕ),
    poly (p + 1) (q + 1) n - poly p q n = S n := by sorry

end OMA.S_oeis_a195673_c2
