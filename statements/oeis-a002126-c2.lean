-- corrects: oeis-a002126
import Mathlib

/-!
# OEIS A002126
https://oeis.org/A002126

证明条目中 T. D. Noe 修正的生成函数公式。允许两个加数分别取零或素数，
按有序对计数。primeSeries 在且仅在素数次数上系数为一。
-/

namespace OMA.S_oeis_a002126_c2

def count (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun p =>
    (Nat.Prime p ∨ p = 0) ∧ (Nat.Prime (n - p) ∨ n - p = 0)).card

def primeSeries : PowerSeries ℕ :=
  PowerSeries.mk fun n => if Nat.Prime n then 1 else 0

theorem main : PowerSeries.mk count = (1 + primeSeries) ^ 2 := by sorry

end OMA.S_oeis_a002126_c2
