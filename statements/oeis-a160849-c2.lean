-- corrects: oeis-a160849
import Mathlib

/-!
OEIS A160849（https://oeis.org/A160849），Colin Barker 的生成函数与递推猜想。
在九行 n 列的格点中，竖线由列编号，横线在 n ≥ 2 时由行编号。
斜线向右定向，下降时先反射行坐标，Bool 记录是否反射。
互素的正步长 (x,y) 给出直线上相邻格点的位移。用倒数第二个格点 p
定位该直线，即 p 与 p+(x,y) 在网格内，p+2(x,y) 在网格外。
矩形与直线的交为区间，故每条至少含两个格点的斜线恰有一个这样的表示。
-/
namespace OMA.S_oeis_a160849_c2
open PowerSeries Finset

def placements (n x y : ℕ) : Finset (ℕ × ℕ) :=
  range (n-x) ×ˢ range (9-y)

def ends (n x y : ℕ) : Finset (ℕ × ℕ) :=
  if 0 < x ∧ Nat.Coprime y x then
    placements n x y \ placements n (2*x) (2*y)
  else ∅

def sloping (n : ℕ) :=
  (univ : Finset Bool) ×ˢ
    (univ : Finset (Fin 8)).sigma fun i =>
      (range n).sigma fun x => ends n x (i.val+1)

def a (n : ℕ) : ℤ :=
  (range n).card + (if 2 ≤ n then (range 9).card else 0 : ℕ) + (sloping n).card

theorem main :
    mk a * ((1-X)^3*(1+X)*(1-X+X^2)*(1+X^2)*(1+X+X^2)*(1+X+X^2+X^3+X^4)*(1+X+X^2+X^3+X^4+X^5+X^6)) = X*(1 + 83*X + 165*X^2 + 382*X^3 + 618*X^4 + 971*X^5 + 1264*X^6 + 1607*X^7 + 1756*X^8 + 1873*X^9 + 1738*X^10 + 1571*X^11 + 1228*X^12 + 935*X^13 + 600*X^14 + 373*X^15 + 174*X^16 + 92*X^17 + 19*X^18 + 9*X^19 + 9*X^20) ∧
    ∀ n : ℕ, 21 < n → a n = - a (n-2) + a (n-5) + a (n-6) + 2*a (n-7) + a (n-8) + a (n-9) - a (n-11) - a (n-12) - 2*a (n-13) - a (n-14) - a (n-15) + a (n-18) + a (n-20) := by
  sorry
end OMA.S_oeis_a160849_c2

