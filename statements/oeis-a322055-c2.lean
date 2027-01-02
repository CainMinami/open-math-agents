-- corrects: oeis-a322055
import Mathlib

/-!
# A322055 的骑士自动机与 Colin Barker 的生成函数

来源 https://oeis.org/A322055 （N. J. A. Sloane，OEIS Foundation，CC BY-SA 4.0）。
分子次数为 12，故齐次递推的起点修正为第 13 代。

每个 ON 格子永久保持点亮。从原点出发，每步每个坐标至多改变 2，
故第 n 代所有 ON 格子都在边界为 ±2n 的正方形内。用整数求和以便书写递推。
-/

namespace OMA.S_oeis_a322055_c2

open PowerSeries

def around {α : Type} (f : ℤ → ℤ → α) (x y : ℤ) : List α :=
  [f (x+1) (y+2), f (x+2) (y+1), f (x-1) (y+2), f (x-2) (y+1),
   f (x+1) (y-2), f (x+2) (y-1), f (x-1) (y-2), f (x-2) (y-1)]

def on : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t+1, x, y =>
    let k := (around (on t) x y).countP id
    on t x y || decide (k = 1 ∨ k = 2)

noncomputable def board (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

noncomputable def a (n : ℕ) : ℤ :=
  ∑ p ∈ board (2*n), ((on n p.1 p.2).toNat : ℤ)

theorem main :
    (∀ n : ℕ, 12 < n → a n = a (n-1) + 2*a (n-4) - 2*a (n-5) - a (n-8) + a (n-9)) ∧
    mk a * ((1 - X)^3 * (1 + X)^2 * (1 + X^2)^2) =
      (1 + 8*X + 32*X^2 + 32*X^3 + 70*X^4 + 24*X^5 + 72*X^6 +
        49*X^8 - 8*X^10 + 16*X^11 - 8*X^12 : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a322055_c2
