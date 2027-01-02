-- corrects: oeis-a165381
import Mathlib

/-!
# OEIS A165381 (R. H. Hardin), https://oeis.org/A165381

用对角线坐标直接列举斜网格的全部染色。行 i 从 0 起，格子 (i,i+j)
的对角线编号为 2i+j。每层按 (内格, 外格) 排列，0 表示格子不存在。
偶数层 2k 的两格分别为 (k-1,k+1)、(k,k)，奇数层 2k+1 的两格
分别为 (k,k+1)、(k-1,k+2)，只取行号在 [0,n) 内的格子。
因此上下左右相邻的格子恰为相邻两层中除外格对外格以外的所有实际格对。
四角在第 0、3、2n-2、2n+1 层的外格，依次为 1、2、3、4。

用图的割定义连通。若给同色格子各标一个布尔值，且每条同色边的两端
标记相等，则两种标记不能同时出现。各色由角点保证非空。
-/

namespace OMA.S_oeis_a165381_c2

abbrev Layer := ℕ × ℕ
abbrev Board := List Layer
abbrev Phase := List Layer

def choices (inner outer : List ℕ) : Phase :=
  inner.flatMap fun i => outer.map fun j => (i,j)

def colors : List ℕ := [1,2,3,4]
def freeLayer := choices colors colors

def top : List Phase :=
  [[(0,1)], choices colors [0], freeLayer, choices colors [2]]

def bottom : List Phase :=
  [choices colors [3], freeLayer, choices colors [0], [(0,4)]]

def twoRows : List Phase :=
  [[(0,1)], choices colors [0], choices colors [3], choices colors [2],
   choices colors [0], [(0,4)]]

/-- 按层做笛卡尔积，逐层独立选择，恰好枚举每个染色一次。
countBoards 将层序反转，使每个染色按对角线编号从大到小存放。 -/
def boards : List Phase → List Board
  | [] => [[]]
  | p :: ps => (boards ps).flatMap fun b => p.map fun x => x :: b

abbrev Bits := Bool × Bool
def emptyBits : Bits := (false,false)
def bothBits : Bits := (true,true)

def occupied (c : ℕ) (x : Layer) : Bits := (x.1 == c, x.2 == c)

/-- 标记只放在此颜色的格子上。检查本层与下一层之间的三条可能的边。 -/
def localCut (x y u v : Bits) : Prop :=
  (u.1 → x.1) ∧ (u.2 → x.2) ∧
  (x.1 → y.1 → u.1 = v.1) ∧ (x.1 → y.2 → u.1 = v.2) ∧
  (x.2 → y.1 → u.2 = v.1)

def respects : List Bits → List Bits → Prop
  | [], [] => True
  | x :: xs, u :: us =>
    localCut x (xs.headD emptyBits) u (us.headD emptyBits) ∧ respects xs us
  | _, _ => False

/-- 两个分量分别表示是否出现过标记 false 和 true。 -/
def includeMarks (x u seen : Bits) : Bits :=
  (seen.1 || (x.1 && !u.1) || (x.2 && !u.2),
   seen.2 || (x.1 && u.1) || (x.2 && u.2))

def marksUsed : List Bits → List Bits → Bits
  | x :: xs, u :: us => includeMarks x u (marksUsed xs us)
  | _, _ => emptyBits

def Connected (xs : List Bits) : Prop :=
  ¬ ∃ us, respects xs us ∧ marksUsed xs us = bothBits

/-- 外格至多有两个邻居。内格有四个同色邻居，当且仅当
前一层两格、本层内格、后一层两格都属于该颜色。这里先检查后三格。 -/
def centerAndNext (xs : List Bits) : Bool :=
  (xs.headD emptyBits).1 && (xs.tail.headD emptyBits == bothBits)

def degreeOK : List Bits → Prop
  | [] => True
  | x :: xs => ¬ (x = bothBits ∧ centerAndNext xs) ∧ degreeOK xs

def legalColor (xs : List Bits) : Prop := Connected xs ∧ degreeOK xs

def Valid (b : Board) : Prop :=
  legalColor (b.map (occupied 1)) ∧ legalColor (b.map (occupied 2)) ∧
  legalColor (b.map (occupied 3)) ∧ legalColor (b.map (occupied 4))

open scoped Classical in
noncomputable def countBoards (ps : List Phase) : ℕ :=
  ((boards ps.reverse).filter fun b => decide (Valid b)).length

/-- n < 2 时无法安放四个不同的角点。n = 2 时第 2 层和第 3 层
分别含左下角和右上角。n ≥ 3 时首尾各四层不重叠。 -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => countBoards twoRows
  | k+3 => countBoards (top ++ List.replicate (2*k) freeLayer ++ bottom)

/-- Colin Barker 的生成函数和闭式，以及 R. H. Hardin 的经验递推。 -/
theorem main :
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk (fun n => (a n : ℚ)) * (1-X)^3 =
       X^2 * (37 + 174*X + 268*X^2 + 249*X^3 + 58*X^4 + 13*X^5 + X^6)) ∧
    (∀ n : ℕ, 5 < n → (a n : ℚ) = 4*(817 - 540*(n:ℚ) + 100*(n:ℚ)^2)) ∧
    (∀ n : ℕ, 9 ≤ n → (a n : ℚ) = 3*a (n-1) - 3*a (n-2) + a (n-3)) := by
  sorry

end OMA.S_oeis_a165381_c2
