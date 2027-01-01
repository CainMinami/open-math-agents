-- corrects: mo-314655
import Mathlib

namespace OMA.S_mo_314655_c2

noncomputable section

def Φ (x : ℝ) := Real.exp (-x) + Real.exp x - 2

def Ψ (x : ℝ) := 1 - Real.exp (-x)

/-- 由方程和初值确定的各阶时间导数。 -/
def jet (α : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => Φ x * jet α n x + Ψ x * jet α n (x - α)

def cutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- 在每条移位轨道的起点，用逐项缩小支集的 Taylor 多项式单项构造解。 -/
def term (a : ℝ) (n : ℕ) (d t : ℝ) : ℝ :=
  (a / n.factorial * (cutoff (d * t) * (d * t) ^ n)) / d ^ n

/-- 直接求解原方程。非零延迟时，在 -1 ≤ x/α < 0 上给出收敛级数，
向 x + α 方向用变常数公式，向 x - α 方向由方程求导递推。 -/
theorem main :
    ∀ α : ℝ, ∃ f : ℝ → ℝ → ℝ,
      (∀ x, f 0 x = 1) ∧
      (∀ t, f t 0 = 1) ∧
      (∀ t x, HasDerivAt (fun u => f u x)
        (Φ x * f t x + Ψ x * f t (x - α)) t) ∧
      (α ≠ 0 → ∀ x : ℝ, -1 ≤ x / α → x / α < 0 →
        ∃ d : ℕ → ℝ, (∀ n, 1 ≤ d n) ∧
          ∀ t, HasSum (fun n => term (jet α n x) n (d n) t) (f t x)) ∧
      (α ≠ 0 → ∀ x : ℝ, 0 ≤ x / α → ∀ t,
        f t x = Real.exp (Φ x * t) *
          (1 + ∫ u in (0 : ℝ)..t, Real.exp (-(Φ x * u)) * Ψ x * f u (x - α))) := by sorry

end

end OMA.S_mo_314655_c2
