-- corrects: mo-503628
import Mathlib

namespace OMA.S_mo_503628_c2

/-! MathOverflow 503628. 对每个前缀允许重新分组。按有序点对计数，
跨组平方距离之和比组内之和多至少 c n²，且各点到其余点的平均平方距离
一致有界，即可保证两端特征值的绝对值均为线性量级。 -/

noncomputable def sqDist {X : Type} [MetricSpace X] (x : ℕ → X) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => dist (x i.val) (x j.val) ^ 2

theorem main : ∀ {X : Type} [MetricSpace X] (x : ℕ → X), Function.Injective x →
    ∀ (c B : ℝ), 0 < c → ∀ (N : ℕ), 0 < N →
    (∀ n ≥ N, ∀ i : Fin n, ∑ j, sqDist x n i j ≤ B * n) →
    (∀ n ≥ N, ∃ s : Fin n → Bool,
      c * (n : ℝ)^2 ≤ ∑ i, ∑ j,
        if s i = s j then -(sqDist x n i j) else sqDist x n i j) →
    ∀ n ≥ N, ∃ lo hi : ℝ,
      IsLeast (spectrum ℝ (sqDist x n)) lo ∧ IsGreatest (spectrum ℝ (sqDist x n)) hi ∧
      -(B * n) ≤ lo ∧ lo ≤ -(c * n) ∧ c * n ≤ hi ∧ hi ≤ B * n := by sorry

end OMA.S_mo_503628_c2
