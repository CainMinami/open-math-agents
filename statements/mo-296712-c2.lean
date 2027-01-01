-- corrects: mo-296712
import Mathlib

/-!
MathOverflow 296712, user253775, https://mathoverflow.net/questions/296712

给出球面截取面积的显式级数。每一项仅由矩阵元素、半边长、半径和维数经
有限多项式运算及 Gamma 函数得到。各扣除项非负且可求和。
在闭矩形的边界上，对应因子恒等于 1，因此也适用于零半边长和一维球面。
-/

namespace OMA.S_mo_296712_c2
open MeasureTheory Metric MvPolynomial
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := sphere (0 : E n) 1
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

variable {n : ℕ}

def directions (A : Mat n) (a : Fin n → ℝ) (r : ℝ) : Set (S n) :=
  {u | ∀ i, |r * ∑ j, A i j * (u.val j)| ≤ a i}

def area (A : Mat n) (a : Fin n → ℝ) (r : ℝ) : ℝ :=
  r ^ (n - 1) * (volume : Measure (E n)).toSphere.real (directions A a r)

def scaleRow (A : Mat n) (a : Fin n → ℝ) (r : ℝ) (i : Fin n) : ℝ :=
  4 * (1 + (|r| * ∑ j, |A i j|) ^ 2 + (a i) ^ 2)

/-- 初值为 1 加上归一化的平方余量，递推在余量非负时趋于 1，否则趋于 0。 -/
def factor (A : Mat n) (a : Fin n → ℝ) (r : ℝ) (i : Fin n) : ℕ → Poly n
  | 0 => 1 + (C (a i) ^ 2 - (C r * ∑ j, C (A i j) * X j) ^ 2) *
      C (scaleRow A a r i)⁻¹
  | k + 1 => let p := factor A a r i k
             p * (1 - (1 - p) ^ 2)

def halfMoment (k : ℕ) : ℝ := 1 / 2 * Real.Gamma (((k : ℝ) + 1) / 2)

def weight (d : Fin n →₀ ℕ) : ℝ :=
  (∏ i, ((1 + (-1 : ℝ) ^ d i) * halfMoment (d i))) /
    halfMoment (n - 1 + ∑ i, d i)

def value (p : Poly n) : ℝ :=
  ∑ d ∈ p.support, p.coeff d * weight d

def seriesCoeff (A : Mat n) (a : Fin n → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  value (∏ i, factor A a r i k)

def deduction (A : Mat n) (a : Fin n → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  seriesCoeff A a r k - seriesCoeff A a r (k + 1)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (A : Mat n), A.PosDef →
    ∀ (a : Fin n → ℝ) (r : ℝ), 0 < r → (∀ i, 0 ≤ a i) →
    (∀ k, 0 ≤ deduction A a r k) ∧ Summable (deduction A a r) ∧
    area A a r = r ^ (n - 1) * (seriesCoeff A a r 0 - ∑' k, deduction A a r k) := by
  sorry

end
end OMA.S_mo_296712_c2
