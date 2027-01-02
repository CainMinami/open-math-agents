-- corrects: mo-65931
import Mathlib

/-!
MathOverflow 65931, Renewal process: domination by product measure
https://mathoverflow.net/questions/65931

用所有整数起点、所有有限连续词的柱集概率指定双向过程的分布。
遇到零时过程独立重启。g n 是该零后至少连续出现 n 个一的概率。
每次零以概率 α 延续零段。若离开零，则一段的长度至少为 n+1 的概率至多为 β^n。
这里不对一段在某个特定长度终止的条件概率作下界假设。
-/

namespace OMA.S_mo_65931_c2

open MeasureTheory Filter Topology
noncomputable section

/-- 从时刻 t 开始，经坐标投影 π 读到指定有限词的指示函数。 -/
def block {A : Type} (π : A → Bool) : ℤ → List Bool → (ℤ → A) → ℝ
  | _, [], _ => 1
  | t, b :: w, x => (if π (x t) = b then 1 else 0) * block π (t + 1) w x

/-- v n 是前 n 位全为一的质量。读到一时平移剩余尾分布，读到零时重启为 g。 -/
def renewal (g : ℕ → ℝ) : (ℕ → ℝ) → List Bool → ℝ
  | v, [] => v 0
  | v, false :: w => (v 0 - v 1) * renewal g g w
  | v, true :: w => renewal g (fun n => v (n+1)) w

/-- 独立同分布的 Bernoulli(p) 过程的有限词概率。 -/
def coin (p : ℝ) : List Bool → ℝ
  | [] => 1
  | false :: w => (1-p) * coin p w
  | true :: w => p * coin p w

def TailLaw (v : ℕ → ℝ) : Prop :=
  v 0 = 1 ∧ Antitone v ∧ (∀ n, 0 ≤ v n) ∧ Tendsto v atTop (𝓝 0)

/-- 平衡剩余尾分布 e 在不观察符号的单步转移下不变。
所有整数起点 t 的词概率都相同，刻画了双向平稳性。 -/
def StationaryRuns (μ : ProbabilityMeasure (ℤ → Bool)) (α β : ℝ) : Prop :=
  ∃ g e : ℕ → ℝ, TailLaw g ∧ g 1 = 1 - α ∧
    (∀ n : ℕ, g (n+1) ≤ (1-α) * β^n) ∧ TailLaw e ∧
    (∀ n : ℕ, (e 0 - e 1) * g n + e (n+1) = e n) ∧
    ∀ t w, (∫ x, block id t w x ∂(μ : Measure (ℤ → Bool))) = renewal g e w

abbrev PairPath := ℤ → Bool × Bool

/-- 一个联合概率测度同时给出逐点顺序、原过程的边缘律和 Bernoulli 乘积边缘律。 -/
def Dominated (μ : ProbabilityMeasure (ℤ → Bool)) : Prop :=
  ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ ∃ ν : ProbabilityMeasure PairPath,
    (∀ᵐ z ∂(ν : Measure PairPath), ∀ i : ℤ, (z i).1 ≤ (z i).2) ∧
    ∀ t w,
      (∫ z, block Prod.fst t w z ∂(ν : Measure PairPath)) =
        (∫ x, block id t w x ∂(μ : Measure (ℤ → Bool))) ∧
      (∫ z, block Prod.snd t w z ∂(ν : Measure PairPath)) = coin p w

theorem main : ∀ (α β : ℝ), 0 ≤ α → α ≤ 1 → 0 ≤ β → β < 1 →
    ∀ μ : ProbabilityMeasure (ℤ → Bool), StationaryRuns μ α β →
      (Dominated μ ↔ 0 < α) := by sorry

end

end OMA.S_mo_65931_c2
