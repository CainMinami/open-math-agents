-- corrects: mo-411878
import Mathlib

/-!
MathOverflow 411878. 两个同步独立简单随机游走的首次碰撞分布。
用全部有限柱集的概率指定独立均匀步长。相对位置取 B 减 A。
有限时间的概率由吸收递推计算，剩余质量对应无穷时刻。
-/

namespace OMA.S_mo_411878_c2
open MeasureTheory
open scoped ENNReal

abbrev Move := Fin 4 × Fin 4
abbrev Point := ℤ × ℤ

def step : Fin 4 → Point := ![(1,0), (-1,0), (0,1), (0,-1)]

def advance (x : Point) (d : Move) : Point :=
  x + (step d.2 - step d.1)

def gap (x : Point) (s : ℕ → Move) : ℕ → Point
  | 0 => x
  | n+1 => advance (gap x s n) (s n)

def firstHit (x : Point) (s : ℕ → Move) (n : ℕ) : Prop :=
  gap x s n = 0 ∧ ∀ k < n, gap x s k ≠ 0

/-- 历史按最近一步在前的顺序存储。 -/
def history (s : ℕ → Move) : ℕ → List Move
  | 0 => []
  | n+1 => s n :: history s n

noncomputable def mass : ℕ → Point → ℝ≥0∞
  | 0, x => if x = 0 then 1 else 0
  | n+1, x => if x = 0 then 0 else
      ∑ d : Move, (16 : ℝ≥0∞)⁻¹ * mass n (advance x d)

theorem main : ∀ (a b : ℤ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → ℕ → Move),
    (∀ l : List Move, MeasurableSet {ω | history (S ω) l.length = l} ∧
      μ {ω | history (S ω) l.length = l} = ((16 : ℝ≥0∞)⁻¹)^l.length) →
    (∀ n, μ {ω | firstHit (a,b) (S ω) n} = mass n (a,b)) ∧
    μ {ω | ∀ n, gap (a,b) (S ω) n ≠ 0} = 1 - ∑' n, mass n (a,b) := by sorry

end OMA.S_mo_411878_c2
