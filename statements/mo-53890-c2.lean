-- corrects: mo-53890
import Mathlib

/-!
# Radon 变换的对数凹性
https://mathoverflow.net/questions/53890

用平行超平面上的概率密度给出变分刻画。每个输入密度 p 在截面 F 上
给出分数 ∫ p log(F/p)，即相对于未归一化的 F 的负相对熵。
在加权平均位置，要求 f 逐点支配某个概率密度乘以平均分数的指数。
判据只使用 f 的取值和测试密度，不需要预先求 Radon 变换。

对每个截面假设可积，确保变换在每一点都有有限实值。
正值集的凸性属于对数凹性的要求，允许截面质量为零。
-/

open MeasureTheory

noncomputable section
namespace OMA.S_mo_53890_c2

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def normalSpace {n : ℕ} (w : Space n) : Submodule ℝ (Space n) := (ℝ ∙ w)ᗮ

def sectionValue {n : ℕ} (f : Space n → ℝ) (w : Space n) (t : ℝ)
    (y : normalSpace w) : ℝ := f (t • w + (y : Space n))

def profile {n : ℕ} (f : Space n → ℝ) (w : Space n) (t : ℝ) : ℝ :=
  ∫ y : normalSpace w, sectionValue f w t y

def logConcave (g : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ {t | 0 < g t} (fun t => Real.log (g t))

def isDensity {E : Type} [MeasureSpace E] (p : E → ℝ) : Prop :=
  (∀ y, 0 ≤ p y) ∧ Integrable p ∧ (∫ y, p y) = 1

def admissible {E : Type} [MeasureSpace E] (F p : E → ℝ) : Prop :=
  isDensity p ∧ (∀ᵐ y ∂volume, 0 < p y → 0 < F y) ∧
    Integrable (fun y => p y * Real.log (F y / p y))

def score {E : Type} [MeasureSpace E] (F p : E → ℝ) : ℝ :=
  ∫ y, p y * Real.log (F y / p y)

def entropyInterpolation {n : ℕ} (f : Space n → ℝ) (w : Space n) : Prop :=
  ∀ (k : ℕ) (a t : Fin k → ℝ) (p : Fin k → normalSpace w → ℝ),
    (∀ i, 0 ≤ a i) → (∑ i, a i) = 1 →
    (∀ i, admissible (sectionValue f w (t i)) (p i)) →
    ∃ q : normalSpace w → ℝ, isDensity q ∧ ∀ y,
      Real.exp (∑ i, a i * score (sectionValue f w (t i)) (p i)) * q y ≤
        f ((∑ i, a i * t i) • w + (y : Space n))

theorem main : ∀ (n : ℕ) (f : Space n → ℝ),
    (∀ x, 0 ≤ f x) →
    (∀ w : Space n, ‖w‖ = 1 → ∀ t, Integrable (sectionValue f w t)) →
    ((∀ w : Space n, ‖w‖ = 1 → logConcave (profile f w)) ↔
      ∀ w : Space n, ‖w‖ = 1 → entropyInterpolation f w) := by sorry

end OMA.S_mo_53890_c2
