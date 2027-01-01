-- corrects: mo-171409
import Mathlib

/-!
MathOverflow 171409. 在原帖已经给出的极小化序列和可行弱 L¹ 极限下，
证明该极限本身是极小元。这里不假设势或其梯度有任何收敛性。
取 d ≥ 3，使用原帖省略归一化常数的牛顿核 ‖z‖^(2-d)。
其分布梯度是局部可积核 (2-d) ‖z‖^(-d) z，故用该核与密度的卷积
表示势的弱梯度。能量用非负积分，允许无穷大。
-/

namespace OMA.S_mo_171409_c2

open MeasureTheory Filter Topology

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

def K (M : ℝ) (u : Space d → ℝ) : Prop :=
  Integrable u ∧ (∀ᵐ x, 0 ≤ u x) ∧ (∫ x, u x) = 1 ∧
  Integrable (fun x => ‖x‖ ^ 2 * u x) ∧ (∫ x, ‖x‖ ^ 2 * u x) ≤ M ∧
  Integrable (fun x => u x * |Real.log (u x)|) ∧ (∫ x, u x * |Real.log (u x)|) ≤ M

noncomputable def gradKernel (z : Space d) : Space d :=
  (2 - (d : ℝ)) • (‖z‖ ^ (-(d : ℝ)) • z)

noncomputable def gradPotential (u : Space d → ℝ) (x : Space d) : Space d :=
  ∫ y, u y • gradKernel (x - y)

noncomputable def F (u : Space d → ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (‖gradPotential u x‖ ^ 2)

def WeakL1 (u : ℕ → Space d → ℝ) (w : Space d → ℝ) : Prop :=
  ∀ b : Space d → ℝ, AEStronglyMeasurable b volume →
    (∃ C : ℝ, ∀ᵐ y, ‖b y‖ ≤ C) →
    Tendsto (fun n => ∫ y, u n y * b y) atTop (𝓝 (∫ y, w y * b y))

theorem main :
    ∀ (d : ℕ), 3 ≤ d → ∀ (M : ℝ), 0 < M →
    ∀ (u : ℕ → Space d → ℝ) (w : Space d → ℝ),
    (∀ n, K M (u n)) → K M w → WeakL1 u w →
    Tendsto (fun n => F (u n)) atTop (𝓝 (⨅ v : {v : Space d → ℝ // K M v}, F v.val)) →
    K M w ∧ ∀ v : Space d → ℝ, K M v → F w ≤ F v := by sorry

end OMA.S_mo_171409_c2
