-- corrects: mo-371820
import Mathlib

/-!
# 用有限线性规划给出干扰速率最大值的任意精度上界

原题来自 Math_Y，https://mathoverflow.net/questions/371820 （CC BY-SA 4.0）。
原题没有指定容许误差。这里证明原问题的上确界恰好等于一族显式线性规划
最优值的下确界，并对任意给定的正误差给出单个规划及可行解的误差保证。
规划规模可能随维数指数增长。

第 i 项速率至多为 log(1 + 1 / βᵢᵢ)，所以只需有限多个速率格点。
每个格点 k 对应一个权重和一个按权重缩放的分配向量。速率下限经指数变换
及清分母后成为线性约束，其中保留了全部交叉干扰。目标使用各格的上端点。
-/

namespace OMA.S_mo_371820_c2
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Interference (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {m n : ℕ}

def feasible (A : Matrix (Fin m) (Fin n) ℝ) (p : Vec m) : Set (Vec n) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ r, ∑ i, A r i * x i ≤ p r}

def term (β : Interference n) (x : Vec n) (i : Fin n) : ℝ :=
  Real.log (1 + x i / (1 + ∑ j, β j i * x j))

def rate (β : Interference n) (x : Vec n) : ℝ := ∑ i, term β x i

def mesh (n : ℕ) (ε : ℝ) : ℝ := ε / ((n : ℝ) + 1)

abbrev Grid (β : Interference n) (ε : ℝ) :=
  (i : Fin n) → Fin (⌊Real.log (1 + 1 / β i i) / mesh n ε⌋₊ + 1)

def level {β : Interference n} {ε : ℝ} (k : Grid β ε) (i : Fin n) : ℝ :=
  ((k i).val : ℝ) * mesh n ε

abbrev Plan (β : Interference n) (ε : ℝ) :=
  (Grid β ε → ℝ) × (Grid β ε → Vec n)

def region (A : Matrix (Fin m) (Fin n) ℝ) (p : Vec m) (β : Interference n)
    (ε : ℝ) : Set (Plan β ε) :=
  {z | (∑ k, z.1 k) = 1 ∧ ∀ k,
    0 ≤ z.1 k ∧ (∀ i, 0 ≤ z.2 k i) ∧
    (∀ r, ∑ i, A r i * z.2 k i ≤ z.1 k * p r) ∧
    ∀ i, (Real.exp (level k i) - 1) * (z.1 k + ∑ j, β j i * z.2 k j) ≤ z.2 k i}

def score {β : Interference n} {ε : ℝ} (z : Plan β ε) : ℝ :=
  ∑ k, z.1 k * ∑ i, (level k i + mesh n ε)

def lpOptima (A : Matrix (Fin m) (Fin n) ℝ) (p : Vec m) (β : Interference n) : Set ℝ :=
  {u | ∃ ε : ℝ, 0 < ε ∧ IsGreatest (score '' region A p β ε) u}

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (p : Vec m)
    (β : Interference n), (∀ i j, 0 < β i j) →
    (∀ ε : ℝ, 0 < ε →
      Convex ℝ (region A p β ε) ∧ ConcaveOn ℝ (region A p β ε) score ∧
      ((region A p β ε).Nonempty ↔ (feasible A p).Nonempty) ∧
      ((feasible A p).Nonempty →
        ∃ u, IsGreatest (score '' region A p β ε) u ∧
          u ∈ upperBounds (rate β '' feasible A p) ∧
          ∃ x ∈ feasible A p, u < rate β x + ε)) ∧
    ((feasible A p).Nonempty →
      ∃ v, IsLUB (rate β '' feasible A p) v ∧ IsGLB (lpOptima A p β) v) := by
  sorry

end
end OMA.S_mo_371820_c2
