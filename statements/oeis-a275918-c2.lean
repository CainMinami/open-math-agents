-- corrects: oeis-a275918
import Mathlib

/-!
# OEIS A275918，螺旋贪心皇后的第二条射线

https://oeis.org/A275918 采用 https://oeis.org/A140101 的等价坐标定义。
原点之后的第 n 组（从 0 编号）对应 (X(n+1), Y(n+1))。
每组由四个旋转对称的皇后组成。已有组占据的行列绝对值为 X、Y，
两族对角线的截距绝对值为 Y-X、Y+X。按壳层 Y 递增搜索，
同一壳层先访问 (Y,-X) 中 X 最大者，即 Y-X 最小者。
从该壳起点 (2Y-1)² 前进 Y-X-1 格到达首个皇后，随后每旋转
四分之一圈前进 2Y 格。第二个皇后 (X,Y) 的编号即 A275918(n)。

猜想见 https://oeis.org/A140101 和 https://oeis.org/A275925 。
从 Y(1)=2 起，差分是依次由 3 的游程和单个 2 组成的无限字，
游程长度由 A275925 的替换生成。同步记录 X 的增量以恢复射线编号。
-/

namespace OMA.S_oeis_a275918_c2

def available (past : List (ℕ × ℕ)) (x y : ℕ) : Prop :=
  0 < x ∧ x < y ∧ ∀ q ∈ past,
    x ≠ q.1 ∧ x ≠ q.2 ∧ y ≠ q.1 ∧ y ≠ q.2 ∧
    y - x ≠ q.2 - q.1 ∧ y - x ≠ q.2 + q.1 ∧
    y + x ≠ q.2 - q.1 ∧ y + x ≠ q.2 + q.1

noncomputable def nextQueen (past : List (ℕ × ℕ)) : ℕ × ℕ :=
  let y := sInf {r : ℕ | ∃ x, available past x r}
  let d := sInf {j : ℕ | ∃ x, available past x y ∧ y - x = j}
  (y - d, y)

noncomputable def history : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => nextQueen (history n) :: history n

noncomputable def queen (n : ℕ) := nextQueen (history n)

noncomputable def A273059 : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let (x, y) := queen (i / 4)
    (2 * y - 1)^2 + (y - x - 1) + (i % 4) * (2 * y)

noncomputable def A275918 (n : ℕ) : ℕ := A273059 (4 * n + 2)

inductive Letter where
  | six | five | three

open Letter

def sigma : Letter → List Letter
  | three => [three, six, five, six]
  | five => [three, six, five, six, five, six]
  | six => [three, six, five, six, six, five, six]

def runs : ℕ → List Letter
  | 0 => [three]
  | k + 1 => (runs k).flatMap sigma

def runLength : Letter → ℕ
  | three => 3
  | five => 5
  | six => 6

def shellSteps (k : ℕ) : List ℕ :=
  (runs k).flatMap fun a => List.replicate (runLength a) 3 ++ [2]

def lateralSteps (k : ℕ) : List ℕ :=
  (runs k).flatMap fun a => match a with
    | three => [2,1,2,1]
    | five => [2,1,2,1,2,1]
    | six => [2,1,2,2,1,2,1]

def predictedX (k n : ℕ) := 1 + ((lateralSteps k).take n).sum
def predictedY (k n : ℕ) := 2 + ((shellSteps k).take n).sum

theorem main : ∀ k : ℕ, k < (shellSteps k).length ∧
    (List.range (shellSteps k).length).map
      (fun i => (queen (i+1)).2 - (queen i).2) = shellSteps k ∧
    ∀ n ≤ (shellSteps k).length,
      queen n = (predictedX k n, predictedY k n) ∧
      (∀ j < 4, A273059 (4 * n + j + 1) + 3 * predictedY k n + predictedX k n =
        4 * predictedY k n ^ 2 + j * (2 * predictedY k n)) ∧
      A275918 n + predictedY k n + predictedX k n = 4 * predictedY k n ^ 2 := by
  sorry

end OMA.S_oeis_a275918_c2
