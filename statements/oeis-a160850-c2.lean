-- corrects: oeis-a160850
import Mathlib

/-!
# OEIS A160850，Colin Barker 的生成函数与递推猜想

https://oeis.org/A160850

以本原整数法向量和整数常数唯一表示穿过格点的直线。
方向参数 (u,v,b) 对应方程 v x - u y = c 或 v x + u y = c。
坐标轴方向只取第一种符号。两格点确定的直线总有这种表示，
因为可以将坐标差除以其最大公约数。
-/

namespace OMA.S_oeis_a160850_c2
open PowerSeries

abbrev Dir := ℕ × ℕ × Bool

def normalized (d : Dir) : Prop :=
  Nat.Coprime d.2.1 d.1 ∧ (d.2.2 = true → 0 < d.1 ∧ 0 < d.2.1)

def grid (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range n ×ˢ Finset.range 10

def intercept (d : Dir) (p : ℕ × ℕ) : ℤ :=
  (d.2.1 : ℤ) * p.1 - (d.1 : ℤ) * (if d.2.2 then -(p.2 : ℤ) else (p.2 : ℤ))

def lines (n : ℕ) : Set (Dir × ℤ) :=
  {L | normalized L.1 ∧ ∃ p ∈ grid n, ∃ q ∈ grid n,
    p ≠ q ∧ intercept L.1 p = L.2 ∧ intercept L.1 q = L.2}

noncomputable def a (n : ℕ) : ℤ := (lines n).ncard

theorem main :
    mk a * ((1-X)^3*(1+X)*(1-X+X^2)*(1+X^2)*(1+X+X^2)*(1+X+X^2+X^3+X^4)*(1+X+X^2+X^3+X^4+X^5+X^6)) = X*(1 + 102*X + 204*X^2 + 472*X^3 + 766*X^4 + 1205*X^5 + 1571*X^6 + 1999*X^7 + 2188*X^8 + 2334*X^9 + 2168*X^10 + 1959*X^11 + 1531*X^12 + 1165*X^13 + 746*X^14 + 462*X^15 + 214*X^16 + 112*X^17 + 21*X^18 + 10*X^19 + 10*X^20) ∧
    ∀ n : ℕ, 21 < n → a n = - a (n-2) + a (n-5) + a (n-6) + 2*a (n-7) + a (n-8) + a (n-9) - a (n-11) - a (n-12) - 2*a (n-13) - a (n-14) - a (n-15) + a (n-18) + a (n-20) := by
  sorry
end OMA.S_oeis_a160850_c2
