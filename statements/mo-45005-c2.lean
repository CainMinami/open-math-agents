-- corrects: mo-45005
import Mathlib

/-!
MathOverflow 45005 的定量问题，取任意维的等维欧氏情形。
在半径 R 的闭球上取临界点，管状邻域及其 Lebesgue 体积在整个目标空间中计算。
对每个 C² 映射给出平方根上界。对从此球映入半径 B 的球的多项式映射，
常数只依赖维数、次数上界和两个球的半径，无须限制各项系数。
-/

namespace OMA.S_mo_45005_c2

open Metric MeasureTheory

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def criticalValues {n : ℕ} (R : ℝ) (f : Space n → Space n) : Set (Space n) :=
  f '' {x ∈ closedBall (0 : Space n) R | ¬ Function.Surjective (fderiv ℝ f x)}

theorem main : ∀ (n : ℕ) (R : ℝ), 0 < R →
    (∀ f : Space n → Space n, ContDiff ℝ 2 f →
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        volume (thickening ε (criticalValues R f)) ≤ ENNReal.ofReal (C * Real.sqrt ε)) ∧
    (∀ (d : ℕ) (B : ℝ), 0 < B → ∃ C : ℝ, 0 < C ∧
      ∀ f : Space n → Space n,
        (∀ i : Fin n, ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧
          ∀ x : Space n, f x i = MvPolynomial.eval (fun j => x j) p) →
        Set.MapsTo f (closedBall 0 R) (closedBall 0 B) →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          volume (thickening ε (criticalValues R f)) ≤ ENNReal.ofReal (C * Real.sqrt ε)) := by
  sorry

end OMA.S_mo_45005_c2
