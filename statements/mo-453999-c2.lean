-- corrects: mo-453999
import Mathlib

/-!
# 正解析势的平面 Dirichlet 问题
https://mathoverflow.net/questions/453999

采用原帖回答中的变分弱解。对任意正解析势给出 Fredholm 相容条件和
解集的完整描述。边值由任意实 H¹ 延拓 G 的迹指定，解与 G 相差一个
H¹₀(Ω) 元素。无需事先假定非共振、势的大小或解算子的紧性。

取边长 R 的正方形包含 Ω 的闭包，用 x = R t 将其化到单位方形。
将对边粘合仅用于表示 Sobolev 空间，Ω 上的零边值空间仍由内部
紧支撑光滑函数取闭包得到。光滑域上的 H¹ 延拓可在方形边缘截断。
-/

namespace OMA.S_mo_453999_c2

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section

abbrev Plane := Fin 2 → ℝ
abbrev Mode := Fin 2 → ℤ
abbrev Torus := UnitAddTorus (Fin 2)
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev μ : Measure Torus := volume

def point (R : ℝ) (t : Torus) : Plane :=
  R • (UnitAddTorus.measurableEquivPiIoc (fun _ => -(1/2 : ℝ)) t).val

/-- 每个边界点附近有光滑正则定义函数。 -/
def SmoothBoundary (Ω : Set Plane) : Prop :=
  ∀ p ∈ frontier Ω, ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧
    ∃ ρ : Plane → ℝ, ContDiffOn ℝ ∞ ρ U ∧ fderiv ℝ ρ p ≠ 0 ∧
      ∀ x ∈ U, (x ∈ Ω ↔ ρ x < 0)

/-- H¹ 的正交坐标。u n 是 Fourier 系数乘以 √(1 + 4π²|n|²)。 -/
abbrev Energy := lp (fun _ : Mode => ℂ) 2

def weight (n : Mode) : ℝ :=
  (Real.sqrt (1 + (2 * Real.pi) ^ 2 * ((n 0 : ℝ)^2 + (n 1 : ℝ)^2)))⁻¹

def coeff (u : Energy) : Energy :=
  ⟨fun n => weight n • u n, by
    refine (lp.memℓp u).mono' (fun n => ?_)
    have h : 1 ≤ Real.sqrt (1 + (2 * Real.pi) ^ 2 * ((n 0 : ℝ)^2 + (n 1 : ℝ)^2)) :=
      Real.one_le_sqrt.mpr (by simp only [le_add_iff_nonneg_right]; positivity)
    rw [norm_smul, Real.norm_eq_abs, weight, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h)⟩

/-- 单位方形上由 H¹ 坐标表示的 L² 函数。 -/
def field (u : Energy) : Lp ℂ 2 μ :=
  UnitAddTorus.mFourierBasis.repr.symm (coeff u)

/-- 将 Ω 内的实试验函数延零，并在 H¹ 范数下取闭线性包。 -/
def zeroTrace (Ω : Set Plane) (R : ℝ) : Submodule ℝ Energy :=
  (Submodule.span ℝ {u : Energy | ∃ φ : Plane → ℝ, ContDiff ℝ ∞ φ ∧
    tsupport φ ⊆ Ω ∧ ∀ᵐ t ∂μ, field u t = (φ (point R t) : ℂ)}).topologicalClosure

/-- 对实函数，这是 ∫_Ω (∇u · ∇v - c u v) dx，其中 v 零边值。
Parseval 给出 H¹ 内积，减掉 L² 项即得梯度项。面积元缩放为 R²，
二维的梯度项在缩放下保持不变。 -/
def form (R : ℝ) (c : Plane → ℝ) (u v : Energy) : ℝ :=
  inner ℝ u v - ∫ t, (1 + R^2 * c (point R t)) * (field u t).re * (field v t).re ∂μ

/-- Δu + c u = 0，边界迹等于 G 的迹。 -/
def Solves (Ω : Set Plane) (R : ℝ) (c : Plane → ℝ) (G u : Energy) : Prop :=
  u - G ∈ zeroTrace Ω R ∧ ∀ v ∈ zeroTrace Ω R, form R c u v = 0

/-- 以实参数 a 考察常数平移，a = 0 即为给定的势。 -/
def shifted (c : Plane → ℝ) (a : ℝ) : Plane → ℝ := fun x => c x + a

/-- N a 是势 c + a 的有限维零边值解空间。边值可解当且仅当与 N a 相容。
非共振时任意边值唯一可解，共振时每个非空解集都是 N a 的平移。
每个有界参数区间中只有有限多个共振值。相同边值下，解的相等
恰好等价于重建的实函数在 Ω 内几乎处处相等。 -/
theorem main : ∀ (Ω : Set Plane), IsOpen Ω → SimplyConnectedSpace Ω → SmoothBoundary Ω →
    ∀ R : ℝ, 0 < R → (∀ x ∈ closure Ω, ∀ i, |x i| < R / 2) →
    ∀ c : Plane → ℝ, (∀ x, 0 < c x) → AnalyticOnNhd ℝ c univ →
    ∃ N : ℝ → Submodule ℝ Energy,
      (∀ M : ℝ, {a : ℝ | |a| ≤ M ∧ N a ≠ ⊥}.Finite) ∧
      ∀ a : ℝ, FiniteDimensional ℝ (N a) ∧
        (∀ w, w ∈ N a ↔ Solves Ω R (shifted c a) 0 w) ∧
        ∀ G : Energy, (∀ᵐ t ∂μ, (field G t).im = 0) →
          ((∃ u, Solves Ω R (shifted c a) G u) ↔ ∀ w ∈ N a, form R (shifted c a) G w = 0) ∧
          ((∃! u, Solves Ω R (shifted c a) G u) ↔ N a = ⊥) ∧
          ∀ u, Solves Ω R (shifted c a) G u →
            (∀ᵐ t ∂μ, (field u t).im = 0 ∧ (point R t ∉ Ω → field u t = field G t)) ∧
            (∀ v, Solves Ω R (shifted c a) G v ↔ v - u ∈ N a) ∧
            ∀ v, Solves Ω R (shifted c a) G v →
              (u = v ↔ ∀ᵐ t ∂μ, point R t ∈ Ω → (field u t).re = (field v t).re) := by sorry

end
end OMA.S_mo_453999_c2
