-- corrects: mo-302090
import Mathlib

/-!
MathOverflow 302090，采用 S. Surace 回答中的尺度变换论证。
在欧氏空间中，空间微分的算子范数等于梯度的长度。
对任意正则密度族，观测单位的改变保持整个参数度量，
却能改变非零的空间 Fisher 信息。因此仅凭参数度量不能恢复它。
-/

namespace OMA.S_mo_302090_c2

open MeasureTheory

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n m : ℕ}

noncomputable def spatial (p : E m → E n → ℝ) (θ : E m) (x : E n) : ℝ :=
  ‖fderiv ℝ (p θ) x‖ ^ 2 / p θ x

noncomputable def param (p : E m → E n → ℝ) (θ u v : E m) (x : E n) : ℝ :=
  fderiv ℝ (fun t => p t x) θ u * fderiv ℝ (fun t => p t x) θ v / p θ x

structure Regular (p : E m → E n → ℝ) : Prop where
  pos : ∀ θ x, 0 < p θ x
  integrable : ∀ θ, Integrable (p θ)
  mass : ∀ θ, (∫ x, p θ x) = 1
  dx : ∀ θ, Differentiable ℝ (p θ)
  dt : ∀ x, Differentiable ℝ (fun t => p t x)
  info : ∀ θ, Integrable (spatial p θ)
  metric : ∀ θ u v, Integrable (param p θ u v)

noncomputable def rescale (c : ℝ) (p : E m → E n → ℝ) (θ : E m) (x : E n) : ℝ :=
  c ^ n * p θ (c • x)

theorem main :
    ∀ (n m : ℕ) (p : E m → E n → ℝ), Regular p → ∀ c : ℝ, 0 < c →
      Regular (rescale c p) ∧
      (∀ θ u v, (∫ x, param (rescale c p) θ u v x) = ∫ x, param p θ u v x) ∧
      (∀ θ, (∫ x, spatial (rescale c p) θ x) = c ^ 2 * ∫ x, spatial p θ x) := by
  sorry

end OMA.S_mo_302090_c2
