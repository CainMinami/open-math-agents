-- corrects: mo-132869
import Mathlib

namespace OMA.S_mo_132869_c2

open MeasureTheory

variable {𝕜 H F : Type} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- 秩至多为 n 的连续线性算子所能达到的算子范数误差集合。 -/
def errors (J : H →L[𝕜] F) (n : ℕ) : Set ℝ :=
  {r | ∃ (A : H →L[𝕜] F) (V : Submodule 𝕜 F), FiniteDimensional 𝕜 V ∧
    Module.finrank 𝕜 V ≤ n ∧ (∀ x, A x ∈ V) ∧ r = ‖J - A‖}

/-- 采用逼近数定义 Hilbert 空间算子的奇异值，从第 0 项开始编号。 -/
noncomputable def singularValue (J : H →L[𝕜] F) (n : ℕ) : ℝ :=
  sInf (errors J n)

/-- Schatten 1 类。 -/
def TraceClass (J : H →L[𝕜] F) : Prop := Summable (singularValue J)

/-- MathOverflow 132869 的几何判据。H 携带子空间自身的 Hilbert 范数，
J 为连续单射。对任意测度，迹类等价于单位球像在各个二进维数下有
加权可求和的一致逼近误差。逼近点无需线性或连续地依赖于 x。
取自然数上的计数测度即为 ℓ² 情形。 -/
theorem main :
    ∀ {𝕜 H Ω : Type} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
      [CompleteSpace H] [MeasurableSpace Ω] (μ : Measure Ω)
      (J : H →L[𝕜] Lp 𝕜 2 μ), Function.Injective J →
    (TraceClass J ↔
      ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable (fun k => (2 : ℝ)^k * ε k) ∧
        ∀ k : ℕ, ∃ V : Submodule 𝕜 (Lp 𝕜 2 μ), FiniteDimensional 𝕜 V ∧
          Module.finrank 𝕜 V ≤ 2^k ∧
          ∀ x : H, ‖x‖ ≤ 1 → ∃ y : V, ‖J x - (y : Lp 𝕜 2 μ)‖ ≤ ε k) := by
  sorry

end OMA.S_mo_132869_c2
