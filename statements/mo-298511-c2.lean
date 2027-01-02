-- corrects: mo-298511
import Mathlib

/-!
# 高维稳定性、周期轨道和吸引域

原题 https://mathoverflow.net/questions/298511 （demitau）提出开放式问题。
这里回答其中的高维定性差异和吸引域问题。对任意二维 Hurwitz 矩阵
（迹负、行列式正），在允许选择常向量和光滑非线性项时，闭单位圆盘上的
光滑动力学可以任意指定。两分量均以半径平方为下界，故非负且超线性增长。
特别地，可以使原点渐近稳定，吸引域恰为开单位圆盘，边界为周期轨道。

对原题特别指出的逐坐标指数项，另给出任意维数的吸引域半空间界。
使用平衡点处 Jacobian 的非负左特征向量。这一界对任意实矩阵都成立，
因此也覆盖所有 Hurwitz 矩阵。圆盘的例子仅针对一般非线性项。
-/

namespace OMA.S_mo_298511_c2

open Set Filter
open scoped Topology ContDiff

abbrev Plane := ℝ × ℝ

def radiusSq (p : Plane) : ℝ := p.1 ^ 2 + p.2 ^ 2

def planar (a b c d : ℝ) (v : Plane) (φ : Plane → Plane) (p : Plane) : Plane :=
  (a * p.1 + b * p.2 + v.1 + (φ p).1, c * p.1 + d * p.2 + v.2 + (φ p).2)

def grows (φ : Plane → Plane) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∀ p, radiusSq p ≤ (φ p).1 ∧ radiusSq p ≤ (φ p).2

def basin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → E) (s : E) : Set E :=
  {p | ∃ x : ℝ → E, x 0 = p ∧ IsIntegralCurveOn x (fun _ => F) (Ici 0) ∧
    Tendsto x atTop (𝓝 s)}

def diskDynamics (F : Plane → Plane) : Prop :=
  F 0 = 0 ∧
  (∀ (T : ℝ), 0 ≤ T → ∀ x : ℝ → Plane, IsIntegralCurveOn x (fun _ => F) (Icc 0 T) →
    radiusSq (x 0) < 1 → radiusSq (x T) ≤ radiusSq (x 0)) ∧
  basin F 0 = {p | radiusSq p < 1} ∧
  IsIntegralCurve (fun t => (Real.cos t, Real.sin t)) (fun _ => F)

noncomputable def expField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (c : ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => A.mulVec x i + v i + c * Real.exp (x i)

def proj {n : ℕ} (w z : Fin n → ℝ) : ℝ := ∑ i, w i * z i

theorem main :
    (∀ a b c d : ℝ, a + d < 0 → 0 < a * d - b * c →
      (∀ G : Plane → Plane, ContDiff ℝ ∞ G →
        ∃ v φ, grows φ ∧ ∀ p, radiusSq p ≤ 1 → planar a b c d v φ p = G p) ∧
      (∃ v φ, grows φ ∧ diskDynamics (planar a b c d v φ))) ∧
    (∀ (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (v : Fin (n+1) → ℝ)
        (c : ℝ), 0 < c → ∀ (u w : Fin (n+1) → ℝ) (μ : ℝ),
      expField A v c u = 0 → (∀ i, 0 ≤ w i) →
      (∀ z, proj w (fun i => A.mulVec z i + c * Real.exp (u i) * z i) = μ * proj w z) →
      (∀ x : ℝ → Fin (n+1) → ℝ, IsIntegralCurveOn x (fun _ => expField A v c) (Ici 0) →
        MonotoneOn (fun t => Real.exp (-μ * t) * proj w (x t - u)) (Ici 0)) ∧
      (∀ s, proj w (s - u) < 0 → basin (expField A v c) s ⊆ {p | proj w (p - u) < 0})) := by
  sorry

end OMA.S_mo_298511_c2
