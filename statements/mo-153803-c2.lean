-- corrects: mo-153803
import Mathlib

/-!
# 随机热方程的生成元与柱函数轨道核

原题 https://mathoverflow.net/questions/153803 及提问者关于 Friedrichs 扩张的补充。
取不变概率 π 下的实 L² 实现。状态在左端为零。原题未指定右端条件，
故在测试函数上允许任意固定的齐次分离边界条件 aφ(1) + bφ'(1) = 0。

问题从已给定的 Markov 半群及其在柱函数上的已知公式出发。这里用积分形式
的弱 Kolmogorov 方程指定该公式。柱函数在普通 L² 范数下的稠密性由证明给出，
无需假设柱函数在图范数下稠密。
结论给出包含这些柱函数的核以及在核上的作用公式。无需断言核严格更大，
在线性情形半群可能已经保持原柱函数空间。
-/

open MeasureTheory Set
open scoped Topology

namespace OMA.S_mo_153803_c2

abbrev Interval := Icc (0 : ℝ) 1
def origin : Interval := ⟨0, le_rfl, zero_le_one⟩
abbrev State := {u : C(Interval, ℝ) // u origin = 0}
noncomputable instance : MeasurableSpace State := borel State
instance : BorelSpace State := ⟨rfl⟩

noncomputable abbrev Obs (π : Measure State) := Lp ℝ 2 π

def Test (a b : ℝ) :=
  {φ : ℝ → ℝ // ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧ a * φ 1 + b * deriv φ 1 = 0} × ℝ

noncomputable def pairing (u : State) (φ : ℝ → ℝ) : ℝ :=
  ∫ x : Interval, u.val x * φ x.val

/-- 任意相移给出正弦和余弦，线性组合允许任意有限个测试方向。 -/
noncomputable def cylinder {a b : ℝ} (q : Test a b) (u : State) : ℝ :=
  Real.cos (pairing u q.1.val + q.2)

noncomputable def reaction (V φ : ℝ → ℝ) (u : State) (x : Interval) : ℝ :=
  deriv V (u.val x) * φ x.val

/-- 弱 Laplacian、势的漂移以及时空白噪声的二阶项。 -/
noncomputable def kolmogorov {a b : ℝ} (V : ℝ → ℝ) (q : Test a b) (u : State) : ℝ :=
  let φ := q.1.val
  (-Real.sin (pairing u φ + q.2)) *
    (pairing u (deriv (deriv φ)) - ∫ x : Interval, reaction V φ u x)
    - (∫ x : Interval, (φ x.val) ^ 2) / 2 * cylinder q u

/-- P 只在非负时间使用，负时间可连续地延拓为恒等算子。 -/
def MarkovRealization (π : Measure State) (P : ℝ → Obs π →L[ℝ] Obs π) : Prop :=
  (∀ f, P 0 f = f) ∧
  (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ f, P (s+t) f = P s (P t f)) ∧
  Continuous (fun p : Obs π × ℝ => P p.2 p.1) ∧
  ∃ K : ℝ → ProbabilityTheory.Kernel State State, ∀ t : ℝ, 0 ≤ t →
    ProbabilityTheory.IsMarkovKernel (K t) ∧
    (∀ A, MeasurableSet A → ∫⁻ u, K t u A ∂π = π A) ∧
    ∀ f : Obs π, ∀ᵐ u ∂π, P t f u = ∫ v, f v ∂(K t u)

/-- 真实生成元的图，用强右导数定义。 -/
def generatorGraph {π : Measure State} (P : ℝ → Obs π →L[ℝ] Obs π) :
    Set (Obs π × Obs π) :=
  {z | HasDerivWithinAt (fun t => P t z.1) z.2 (Ioi 0) 0}

set_option maxHeartbeats 600000 in
/-- 核为所有 Pₜ F 的线性包，作用为 Pₜ F ↦ Pₜ L₀F。图的闭包恰为生成元的图。 -/
theorem main :
    ∀ (V : ℝ → ℝ) (hV : Differentiable ℝ V) (hbound : ∃ C, ∀ r, |V r| ≤ C)
    (a b : ℝ) (hbc : a ≠ 0 ∨ b ≠ 0)
    (π : Measure State) [IsProbabilityMeasure π]
    (P : ℝ → Obs π →L[ℝ] Obs π) (hP : MarkovRealization π P)
    (hint : ∀ q : Test a b, ∀ᵐ u ∂π, Integrable (reaction V q.1.val u))
    (hcyl : ∀ q : Test a b, MemLp (cylinder q) 2 π)
    (hkol : ∀ q : Test a b, MemLp (kolmogorov V q) 2 π),
    let F : Test a b → Obs π := fun q => (hcyl q).toLp (cylinder q)
    let B : Test a b → Obs π := fun q => (hkol q).toLp (kolmogorov V q)
    (∀ (q : Test a b) (t : ℝ), 0 ≤ t → P t (F q) - F q = ∫ s in (0 : ℝ)..t, P s (B q)) →
    closure (Submodule.span ℝ
      {z : Obs π × Obs π | ∃ (q : Test a b) (t : ℝ), 0 ≤ t ∧
        z = (P t (F q), P t (B q))} : Set (Obs π × Obs π)) = generatorGraph P := by sorry

end OMA.S_mo_153803_c2
