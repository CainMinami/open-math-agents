-- corrects: oeis-a185726
import Mathlib

/-!
A185726 第 14 版写明正确定义未知，旧程序生成 A213922。对公布的数组取
相邻矩形的混合差分，恰好得到 A185726 第 7 版所引用的 A185725 的对应项。
这两个条目均由 Kimberling 在同一天给出。他在 A144112 中定义了矩形累加，
在同日的 A185730 中也使用了这个运算。这里提出用 A185725 的矩形累加来
重建 A185726。行列下标都从 0 开始。

定理包括全部 96 项的核对，以及重建的唯一性范围。仿照 A185725 的分区，
允许权重在对角线两侧各为任意总次数不超过二的多项式。唯一性限于此类，
有限数据本身无法确定任意无限延拓。首行、首列和递推都不作为重建的前提。

按 Fischer 猜想中的递推特征 (4, -6, 4, -1)，把原文的分子 1-X^4 更正为
分母 (1-X)^4。各行分子可以不同，在 1 处的值非零，故该分母不能再约分。

https://oeis.org/A185726
https://raw.githubusercontent.com/oeis/oeisdata/571197984aeda7b8b680fe3a1f6a43f9898cd441/seq/A185/A185726.seq
https://oeis.org/A185725
https://oeis.org/A144112
https://oeis.org/A185730
https://oeis.org/A049480
https://oeis.org/A081489
-/

namespace OMA.S_oeis_a185726_c2

open Finset
open scoped Polynomial PowerSeries

/-- A185725 的权重。 -/
def weight (i j : ℕ) : ℕ :=
  if i ≤ j then j^2 + 2*i + 1 else i^2 + 2*j + 2

def accumulate (w : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  ∑ b ∈ range (j+1), ∑ a ∈ range (i+1), w a b

def table : ℕ → ℕ → ℕ := accumulate weight

/-- A185726 按下降副对角线列出的全部数据。 -/
def published : List ℕ :=
  [1, 3,4, 8,10,10, 18,22,24,21, 35,44,45,48,39,
   61,80,81,84,86,66, 98,134,138,136,144,142,104,
   148,210,222,216,220,231,220,155, 213,312,339,332,325,340,351,324,221,
   295,444,495,492,475,480,504,510,458,304,
   396,610,696,704,680,666,690,720,714,626,406,
   518,814,948,976,950,918,924,965,996,969,832,529,
   663,1060,1257,1316,1295,1248,1225,1260,1315,1340,1281,1080,675,
   833,1352,1629,1732,1725]

def position (i j : ℕ) : ℕ := (i+j)*(i+j+1)/2 + i

def Matches (t : ℕ → ℕ → ℕ) : Prop :=
  ∀ i j : Fin 14, position i.val j.val < 96 →
    published[position i.val j.val]? = some (t i.val j.val)

def QuadraticOn (s : ℕ → ℕ → Prop) (w : ℕ → ℕ → ℕ) : Prop :=
  ∃ a b c d e f : ℚ, ∀ i j : ℕ, s i j →
    (w i j : ℚ) = a*i^2 + b*i*j + c*j^2 + d*i + e*j + f

def TwoQuadratics (w : ℕ → ℕ → ℕ) : Prop :=
  QuadraticOn (fun i j => i ≤ j) w ∧ QuadraticOn (fun i j => j < i) w

def a049480 (n : ℕ) : ℚ :=
  (2*(n : ℚ)-1)*((n : ℚ)^2-n+6)/6

def a081489 (n : ℕ) : ℚ :=
  (n : ℚ)*(2*(n : ℚ)^2-3*n+7)/6

def entry (i j : ℕ) : ℚ := table i j

noncomputable def rowSeries (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (entry i)

theorem main :
    Matches table ∧ TwoQuadratics weight ∧
    (∀ w, TwoQuadratics w → Matches (accumulate w) → w = weight) ∧
    (∀ i : ℕ, entry i 0 = a049480 (i+1)) ∧
    (∀ j : ℕ, entry 0 j = a081489 (j+1)) ∧
    (∀ i j : ℕ, i ≤ j+1 →
      entry i (j+4) = 4*entry i (j+3) - 6*entry i (j+2) + 4*entry i (j+1) - entry i j) ∧
    (∀ i : ℕ, ∃ P : ℚ[X],
      rowSeries i * (1 - PowerSeries.X)^4 = (P : PowerSeries ℚ) ∧
      P.eval 1 = 2*((i : ℚ)+1)) := by sorry

end OMA.S_oeis_a185726_c2
