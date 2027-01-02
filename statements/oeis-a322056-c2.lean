-- corrects: oeis-a322056
import Mathlib

/-!
# OEIS A322056，骑士步自动机每代新点亮的格数

来源 https://oeis.org/A322056 和 https://oeis.org/A322055
（N. J. A. Sloane，Colin Barker 的猜想，OEIS Foundation，CC BY-SA 4.0）。
分母等于 (1-X^4)^2，分子在次数 10、11、12 仍有非零项，故齐次递推从 13 开始。

初态和更新规则在坐标交换、变号下不变，故在基本区域 x ≥ y ≥ 0 存储状态。
当 x ≥ 2y 时以 (i,j) = (x-2y,y) 编号，否则以 (2y-x-1,x-y) 编号。
每次更新仍逐一计入原棋盘的八个邻居，即使其中几个落在同一个对称轨道。
每代只有有限个非零项，因为每步每个坐标最多变化 2。
-/

namespace OMA.S_oeis_a322056_c2

open PowerSeries

abbrev Cell := Bool × ℕ × ℕ

def pos : Cell → ℤ × ℤ
  | (false, i, j) => (i + 2 * (j : ℤ), j)
  | (true, i, j) => (i + 1 + 2 * (j : ℤ), i + 1 + (j : ℤ))

def locate (x y : ℤ) : Cell :=
  let u := max x.natAbs y.natAbs
  let v := min x.natAbs y.natAbs
  if 2 * v ≤ u then (false, u - 2*v, v) else (true, 2*v - u - 1, u - v)

def moves : List (ℤ × ℤ) :=
  [(1,2), (2,1), (-1,2), (-2,1), (1,-2), (2,-1), (-1,-2), (-2,-1)]

def near (p : Cell) (d : ℤ × ℤ) : Cell :=
  locate ((pos p).1 + d.1) ((pos p).2 + d.2)

def update (b : Bool) (l : List Bool) : Bool :=
  let c := l.count true
  b || decide (c = 1 ∨ c = 2)

def on : ℕ → Cell → Bool
  | 0, p => decide (p = (false, 0, 0))
  | n+1, p => update (on n p) (moves.map fun d => on n (near p d))

def weight : Cell → ℕ
  | (false, i, 0) => if i = 0 then 1 else 4
  | (true, _, 0) => 4
  | _ => 8

/-- 第零代计入种子，此后只计从灭到亮的格子，即 A322055 的一阶差分。 -/
def fresh (n : ℕ) (p : Cell) : ℤ :=
  if on n p && !(match n with | 0 => false | t+1 => on t p) then weight p else 0

noncomputable def sector (k : Bool) (n : ℕ) : ℤ :=
  ∑' i : ℕ, ∑' j : ℕ, fresh n (k,i,j)

noncomputable def a (n : ℕ) : ℤ := sector false n + sector true n

theorem main :
    (∀ n : ℕ, 12 < n → a n = 2 * a (n - 4) - a (n - 8)) ∧
    mk a * ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2) =
      (1 + 8 * X + 32 * X ^ 2 + 32 * X ^ 3 + 70 * X ^ 4 + 24 * X ^ 5 +
       72 * X ^ 6 + 49 * X ^ 8 - 8 * X ^ 10 + 16 * X ^ 11 - 8 * X ^ 12 : PowerSeries ℤ) := by sorry

end OMA.S_oeis_a322056_c2
