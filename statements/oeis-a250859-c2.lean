-- corrects: oeis-a250859
import Mathlib

/-!
# OEIS A250859

https://oeis.org/A250859

每个相邻的二行二列子阵都满足两个不等式。第一个不等式将水平差的
比较移项，避免自然数减法截断。第二个不等式比较相邻两列的纵向最小值。
直接对八行数组计数。生成函数从下标 1 开始。
-/

namespace OMA.S_oeis_a250859_c2

def block (p q r s : Fin 4) : Prop :=
  q.val + r.val ≤ s.val + p.val ∧ min p.val r.val ≤ min q.val s.val

def fits {n : ℕ} (x y : Fin (n+1) → Fin 4) : Prop :=
  ∀ j : Fin n, block (x j.castSucc) (x j.succ) (y j.castSucc) (y j.succ)

def valid {m n : ℕ} (x : Fin (m+1) → Fin (n+1) → Fin 4) : Prop :=
  ∀ i : Fin m, fits (x i.castSucc) (x i.succ)

noncomputable def a (n : ℕ) : ℚ :=
  Nat.card {x : Fin 8 → Fin (n+1) → Fin 4 // valid x}

theorem main :
    (∀ n : ℕ, 1 ≤ n → a n = 15887/18*(n:ℚ)^6 + 39464/3*(n:ℚ)^5 + 2674189/36*(n:ℚ)^4 + 462227/2*(n:ℚ)^3 + 12645859/36*(n:ℚ)^2 + 743119/3*(n:ℚ) + 65536) ∧
    (∀ n : ℕ, 7 < n → a n = 7*a (n-1) - 21*a (n-2) + 35*a (n-3) - 35*a (n-4) +
      21*a (n-5) - 7*a (n-6) + a (n-7)) ∧
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk (fun n => if n = 0 then 0 else a n) * (1-X)^7 =
       X * (983950 - 1406733*X + 2363648*X^2 - 2238796*X^3 + 1326626*X^4 - 458751*X^5 + 65536*X^6)) := by
  sorry

end OMA.S_oeis_a250859_c2
