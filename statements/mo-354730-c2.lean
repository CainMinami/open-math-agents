-- corrects: mo-354730
import Mathlib

/-!
MathOverflow 354730，半线性抛物方程的下界保持问题。
以半群 S 表示可能无界的生成元 A，采用变常数公式定义 mild solution。
切向条件只涉及 S、f 和任意阈值 η，无需 η 属于 A 的定义域。
它保证从零时刻或任意稍后时刻出发的解保持下界。若每个允许的
时空起点都有局部解，则对所有这些初值保持下界也必然满足该条件。
https://mathoverflow.net/questions/354730
-/

namespace OMA.S_mo_354730_c2

open Set Filter
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]

/-- 正解析半群在正时间上算子范数解析。负时间可用 S(0) 连续延拓，
仅用于方便表述强连续性。显式列出紧时间区间上的一致有界性。 -/
structure PositiveAnalytic (S : ℝ → X →L[ℝ] X) : Prop where
  zero : ∀ x, S 0 x = x
  add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, S (s + t) x = S s (S t x)
  positive : ∀ t : ℝ, 0 ≤ t → Monotone (S t)
  strong : Continuous (fun p : ℝ × X => S p.1 p.2)
  bounded : ∀ b : ℝ, 0 < b → ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 b, ‖S t‖ ≤ M
  analytic : AnalyticOnNhd ℝ S (Ioi 0)

/-- 在任意子区间上满足 y' = Ay + f(t,y) 的变常数公式。 -/
def Mild (S : ℝ → X →L[ℝ] X) (f : ℝ × X → X) (a b : ℝ) (y : ℝ → X) : Prop :=
  ContinuousOn y (Icc a b) ∧
  ∀ t ∈ Icc a b, ∀ u ∈ Icc t b,
    y u = S (u - t) (y t) + ∫ s in t..u, S (u - s) (f (s, y s))

/-- 半群 Euler 步至上锥的距离除以步长后，下极限为零。 -/
def Tangent (S : ℝ → X →L[ℝ] X) (f : ℝ × X → X) (η : X) (T : ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, ∀ x : X, η ≤ x → ∀ ε : ℝ, 0 < ε →
    ∃ᶠ u in 𝓝[>] t, ∃ z : X, η ≤ z ∧
      ‖z - (S (u - t) x + (u - t) • f (t, x))‖ ≤ ε * (u - t)

/-- 对每个初始时刻 a（包括 0）与初值 y₀，在解存在的时间内保持下界。 -/
def Invariant (S : ℝ → X →L[ℝ] X) (f : ℝ × X → X) (η : X) (T : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b < T → ∀ (y₀ : X) (y : ℝ → X),
    η ≤ y₀ → y a = y₀ → Mild S f a b y → ∀ t ∈ Icc a b, η ≤ y t

theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [Lattice X] [IsOrderedAddMonoid X] [IsOrderedModule ℝ X] [HasSolidNorm X]
      (T : ℝ) (_hT : 0 < T) (S : ℝ → X →L[ℝ] X) (f : ℝ × X → X) (η : X),
    PositiveAnalytic S → LocallyLipschitzOn (Ico 0 T ×ˢ (univ : Set X)) f →
    (Tangent S f η T → Invariant S f η T) ∧
    ((∀ a ∈ Ico 0 T, ∀ x : X, η ≤ x →
        ∃ b : ℝ, a < b ∧ b < T ∧ ∃ y : ℝ → X, y a = x ∧ Mild S f a b y) →
      Invariant S f η T → Tangent S f η T) := by sorry

end OMA.S_mo_354730_c2
