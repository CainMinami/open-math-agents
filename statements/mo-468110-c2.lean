-- corrects: mo-468110
import Mathlib

/-!
原题 https://mathoverflow.net/questions/468110

固定自由解的三个初值。用一、二阶导函数作见证，在零点取右导数。
对每个谱参数证明半轴上存在唯一解，并对任意连续候选函数证明初值问题与
Volterra 方程等价。原公式在 k = 0 有分母零，此时单独给出多项式核。
可分离性按原题固定 x、分离 ξ 和 k，允许因子任意且不要求连续。
-/

namespace OMA.S_mo_468110_c2

open Complex Set Filter Topology
open scoped ContDiff

noncomputable def alpha : ℂ := cexp (2 * Real.pi * I / 3)

noncomputable def rate (k : ℂ) (j : Fin 3) : ℂ := I * alpha ^ (j : ℕ) * k

noncomputable def green (k : ℂ) (d : ℝ) : ℂ :=
  if k = 0 then -(d : ℂ)^2 / 2 else
    (1 / (3 * k^2)) * (cexp (I * k * d) + alpha * cexp (I * alpha * k * d) +
      alpha^2 * cexp (I * alpha^2 * k * d))

def IVP (u : ℝ → ℝ) (k : ℂ) (j : Fin 3) (ψ : ℝ → ℂ) : Prop :=
  ∃ v w : ℝ → ℂ, ψ 0 = 1 ∧ v 0 = rate k j ∧ w 0 = rate k j ^ 2 ∧
    ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt ψ (v x) (Ici 0) x ∧
      HasDerivWithinAt v (w x) (Ici 0) x ∧
      HasDerivWithinAt w (((I * k)^3 - (u x : ℂ)) * ψ x) (Ici 0) x

def Volterra (u : ℝ → ℝ) (k : ℂ) (j : Fin 3) (ψ : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ψ x = cexp (rate k j * x) +
    ∫ ξ in (0 : ℝ)..x, green k (x - ξ) * ((u ξ : ℂ) * ψ ξ)

def Separable (u : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℝ → ℂ) (b : Fin n → ℂ → ℂ),
    ∀ ξ ∈ Icc 0 x, ∀ k : ℂ, k ≠ 0 →
      green k (x - ξ) * (u ξ : ℂ) = ∑ i, a i ξ * b i k

theorem main :
    ∀ u : ℝ → ℝ, ContDiffOn ℝ ∞ u (Ici 0) → Tendsto u atTop (𝓝 0) →
      (∀ (k : ℂ) (j : Fin 3),
        (∃ ψ : ℝ → ℂ, ContinuousOn ψ (Ici 0) ∧ IVP u k j ψ ∧ Volterra u k j ψ ∧
          ∀ φ : ℝ → ℂ, ContinuousOn φ (Ici 0) → Volterra u k j φ → EqOn φ ψ (Ici 0)) ∧
        (∀ ψ : ℝ → ℂ, ContinuousOn ψ (Ici 0) → (IVP u k j ψ ↔ Volterra u k j ψ))) ∧
      (∀ x : ℝ, 0 < x → (Separable u x ↔ ∀ ξ ∈ Icc 0 x, u ξ = 0)) := by sorry

end OMA.S_mo_468110_c2
