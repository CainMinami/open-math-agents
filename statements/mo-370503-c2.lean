-- corrects: mo-370503
import Mathlib

/-!
# 积分微分方程的幂级数通解

https://mathoverflow.net/questions/370503

取 u = (y, F)，其中 F 是 x y 的原函数，保留任意积分常数。这里处理 n ≥ 1。
当 h ≠ 0 时，u' = (A + x B + x² D) u，初值 (y(0), F(0)) 可任取。
将原题的“更简单”具体化为无需 HeunT、仅用四则运算递推系数的全平面收敛级数。
当 h = 0 时，在 x² + k ≠ 0 的各区间上 y = C |x² + k|^((n-2)/2)
（Real.log 取绝对值的对数），并给出包括奇点在内的可微解判定条件。
-/

namespace OMA.S_mo_370503_c2

noncomputable section
open Complex Set

abbrev State := ℂ × ℂ
abbrev Op := State →L[ℂ] State

def SolvesAt (n : ℕ) (h k : ℝ) (u : ℝ → State) (x : ℝ) : Prop :=
  DifferentiableAt ℝ (fun t => (u t).1) x ∧
  HasDerivAt (fun t => (u t).2) ((x : ℂ) * (u x).1) x ∧
  -(n : ℂ) * (u x).2 + I * h * deriv (fun t => (u t).1) x +
    ((x : ℂ)^2 + k) * (u x).1 = 0

def A (n : ℕ) (h k : ℝ) : Op :=
  ((I * h)⁻¹ • ((n : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ -
    (k : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ)).prod 0

def B : Op := (0 : State →L[ℂ] ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)

def D (h : ℝ) : Op :=
  ((-(I * h)⁻¹) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod 0

/-- 前两项补零，分别对应次数 -2 和 -1。次数 m 的系数存放在 m+2 处。 -/
def coeff (a b d : Op) (p : State) : ℕ → State
  | 0 => 0
  | 1 => 0
  | 2 => p
  | m + 3 => ((m : ℂ) + 1)⁻¹ • (a (coeff a b d p (m+2)) +
      b (coeff a b d p (m+1)) + d (coeff a b d p m))

def series (n : ℕ) (h k : ℝ) (p : State) (z : ℂ) : State :=
  ∑' m : ℕ, z^m • coeff (A n h k) B (D h) p (m+2)

def branch (n : ℕ) (k x : ℝ) : ℂ :=
  Real.exp ((((n : ℝ) - 2) / 2) * Real.log (x^2 + k))

theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ (h k : ℝ), (k = 1 ∨ k = 0 ∨ k = -1) →
    (h ≠ 0 → ∀ p : State,
      (∀ z : ℂ, Summable fun m : ℕ => z^m • coeff (A n h k) B (D h) p (m+2)) ∧
      AnalyticOnNhd ℂ (series n h k p) univ ∧
      series n h k p 0 = p ∧
      (∀ x : ℝ, SolvesAt n h k (fun t => series n h k p t) x) ∧
      ∀ u : ℝ → State, u 0 = p → (∀ x, SolvesAt n h k u x) →
        ∀ x : ℝ, u x = series n h k p x) ∧
    (h = 0 → ∀ s : Set ℝ, IsOpen s → ∀ u : ℝ → State,
      (∀ x ∈ s, SolvesAt n h k u x) ↔
      (∀ x ∈ s, DifferentiableAt ℝ (fun t => (u t).1) x ∧
        (u x).2 = ((x : ℂ)^2 + k) * (u x).1 / n ∧
        (x^2 + k = 0 → ((n : ℂ) - 2) * x * (u x).1 = 0)) ∧
      ∀ r : Set ℝ, IsOpen r → IsPreconnected r → r ⊆ s →
        (∀ x ∈ r, x^2 + k ≠ 0) → ∃ c : ℂ, ∀ x ∈ r, (u x).1 = c * branch n k x) := by
  sorry

end
end OMA.S_mo_370503_c2
