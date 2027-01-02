-- corrects: mo-332122
import Mathlib

/-!
MathOverflow 332122, https://mathoverflow.net/questions/332122

采用通常的周期胞腔解释，即每个坐标均以 T 为周期。用周期 C¹ 函数在
函数及其一阶导数的 L² 图范数下的闭包定义周期 H¹。D 是弱微分，
取其算子范数，与通常的梯度范数等价。函数和微分均以周期代表元表示。

给出一族插值指数为 1/2 的 Gagliardo–Nirenberg 不等式。令 q = n/(n-1)，
左端 ‖u²‖_q 即 ‖u‖_{2q}²。右端保留低阶项以容纳非零常数函数。
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace OMA.S_mo_332122_c2

abbrev X (n : ℕ) := Fin n → ℝ

def Periodic {n : ℕ} {F : Type} (T : ℝ) (f : X n → F) : Prop :=
  ∀ (k : Fin n → ℤ) (x : X n), f (x + fun i => (k i : ℝ) * T) = f x

noncomputable def cell (n : ℕ) (T : ℝ) : Measure (X n) :=
  volume.restrict (Set.Icc 0 (fun _ => T))

def PeriodicH1 {n : ℕ} (T : ℝ) (u : X n → ℂ) (D : X n → X n →L[ℝ] ℂ) : Prop :=
  Periodic T u ∧ Periodic T D ∧ MemLp u 2 (cell n T) ∧ MemLp D 2 (cell n T) ∧
  ∃ v : ℕ → X n → ℂ, (∀ j, ContDiff ℝ 1 (v j)) ∧ (∀ j, Periodic T (v j)) ∧
    Tendsto (fun j => eLpNorm (v j - u) 2 (cell n T)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fderiv ℝ (v j) - D) 2 (cell n T)) atTop (𝓝 0)

theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ T : ℝ, 0 < T →
    ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (u : X n → ℂ) (D : X n → X n →L[ℝ] ℂ), PeriodicH1 T u D →
      eLpNorm (fun x => u x * u x) (NNReal.conjExponent n) (cell n T) ≤
        C * (eLpNorm u 2 (cell n T) *
          (eLpNorm u 2 (cell n T) + eLpNorm D 2 (cell n T))) := by sorry

end OMA.S_mo_332122_c2
