-- corrects: mo-145622
import Mathlib

/-!
# 对称矩阵束的逐列逆更新
原题 https://mathoverflow.net/questions/145622

把 sA+B 除以 s 后，只需改变 B 的系数。每列的增量可以全部放在
递归前、全部放在递归后，或前后各一半。按此顺序尝试，遇到零主元
就回溯。每条成功路径有 2n 个秩至多一的步骤，只求一阶矩阵的逆。
这是精确算术算法，未对回溯总次数给出多项式界，也不保证数值稳定性。
-/

namespace OMA.S_mo_145622_c2

open Matrix
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

/-- 只读取同一块内的列元素。 -/
def columnPart (D : Mat n) (b : Fin n → ℕ) (i : Fin n) :
    Matrix (Fin n) Unit ℝ :=
  of fun j _ => if b j = b i then D j i else 0

def selector (i : Fin n) : Matrix Unit (Fin n) ℝ :=
  of fun _ j => if j = i then 1 else 0

/-- 输入 R 为当前逆。先算一列和一行，再做外积。 -/
def step (D : Mat n) (b : Fin n → ℕ) (i : Fin n) (a : ℝ) (R S : Mat n) : Prop :=
  let U := a • columnPart D b i
  let V := selector i
  let P := (1 : Matrix Unit Unit ℝ) + V * R * U
  P () () ≠ 0 ∧ S = R - (R * U * P⁻¹) * (V * R)

/-- 有限分支的更新过程，空列表直接返回输入。 -/
def sweep (D : Mat n) (b : Fin n → ℕ) (d : ℝ) :
    List (Fin n) → Mat n → Mat n → Prop
  | [], R, S => S = R
  | i :: l, R, S => ∃ a : ℝ, (a = d ∨ a = 0 ∨ a = d / 2) ∧
      ∃ T W, step D b i a R T ∧ sweep D b d l T W ∧ step D b i (d - a) W S

/-- 可从 B 的逆或 A 的逆初始化。之后每次只输入旧逆和新旧参数，
使用 B 的分块列。所有成功输出均为正确的对称逆，奇异时无成功输出。 -/
theorem main : ∀ (n : ℕ) (A B : Mat n) (block : Fin n → ℕ),
    A.IsSymm → B.IsSymm → IsUnit A → IsUnit B →
    (∀ i j, block i ≠ block j → B i j = 0) →
    ∀ t : ℝ, 0 < t → ∀ Y : Mat n,
    let good := IsUnit (t • A + B) ∧ Y = (t • A + B)⁻¹ ∧ Y.IsSymm
    let cols := (Finset.univ : Finset (Fin n)).toList
    (sweep A (fun _ => 0) t cols B⁻¹ Y ↔ good) ∧
    (sweep B block t⁻¹ cols A⁻¹ (t • Y) ↔ good) ∧
    (∀ s : ℝ, 0 < s → ∀ X : Mat n, (s • A + B) * X = 1 →
      (sweep B block (t⁻¹ - s⁻¹) cols (s • X) (t • Y) ↔ good)) := by sorry

end
end OMA.S_mo_145622_c2
