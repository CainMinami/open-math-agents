-- corrects: mo-335204
import Mathlib

/-!
MathOverflow 335204, https://mathoverflow.net/questions/335204

按原题的 K_N 取 k = 0, …, N-1，保留左端的非对称阈值。
分子是密度和的平方，展开即为原题的双重和。
原帖的 1.81 和 0.88 是有限范围的回归指数。这里给出两项的渐近阶，
并断言对充分大的 N 最大值确实取得，步长界适用于每个最大点。
-/

namespace OMA.S_mo_335204_c2
open Finset MeasureTheory ProbabilityTheory Set Filter Real
noncomputable section

def density : ℝ → ℝ := gaussianPDFReal 0 1
def phi (t : ℝ) : ℝ := (gaussianReal 0 1).real (Iic t)
def threshold (n : ℕ) (x : ℝ) (i : ℕ) : ℝ := ((i : ℝ) - n / 2) * x
def numeratorRoot (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range n, density (threshold n x i)
def denominator (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n,
    phi (-threshold n x (max i j)) * phi (threshold n x (min i j))
def chi (n : ℕ) (x : ℝ) : ℝ := (numeratorRoot n x)^2 / denominator n x

theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x → chi n x ≤ chi n d) ∧
      ∀ d : ℝ, 0 < d → (∀ x : ℝ, 0 < x → chi n x ≤ chi n d) →
        c * √(log n) / n ≤ d ∧ d ≤ C * √(log n) / n ∧
        c * log n / (n : ℝ)^2 ≤ 1 - chi n d ∧
        1 - chi n d ≤ C * log n / (n : ℝ)^2 := by
  sorry

end
end OMA.S_mo_335204_c2
