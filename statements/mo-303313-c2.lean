-- corrects: mo-303313
import Mathlib

/-!
# 连续 Sobolev 函数的完备性与点值控制

原题 https://mathoverflow.net/questions/303313 的补充及评论讨论了交空间在
H¹ 范数下的完备性。这里给出一般完备性问题的否定回答，适用于维数至少为三的
任意非空开集。还要求在任一指定内点构造光滑的 H¹ Cauchy 列，其点值趋于正无穷，
从而 H¹ 范数也不能控制局部一致收敛。一维区间上的插值例子不用于此结论。
-/

namespace OMA.S_mo_303313_c2

open MeasureTheory Filter
open scoped ContDiff

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- 函数及其弱微分的 L² 类。二次直和给出标准 H¹ 范数，微分的对偶范数等于梯度长度。 -/
abbrev Data {n : ℕ} (Ω : Set (Space n)) :=
  WithLp 2 (Lp ℝ 2 (volume.restrict Ω) ×
    Lp (Space n →L[ℝ] ℝ) 2 (volume.restrict Ω))

/-- 对每个方向及支撑紧含于 Ω 的光滑测试函数，要求弱导数恒等式成立。 -/
def H1 {n : ℕ} (Ω : Set (Space n)) : Set (Data Ω) :=
  {u | ∀ (φ : Space n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : Space n, (∫ x in Ω, u.fst x * fderiv ℝ φ x v) =
      -(∫ x in Ω, u.snd x v * φ x)}

/-- H¹(Ω) 中具有连续代表的元素，沿用 H¹ 的度量。 -/
def H {n : ℕ} (Ω : Set (Space n)) : Set (Data Ω) :=
  {u | u ∈ H1 Ω ∧ ∃ f : Space n → ℝ, ContinuousOn f Ω ∧ u.fst =ᵐ[volume.restrict Ω] f}

theorem main :
    ∀ (n : ℕ), 3 ≤ n → ∀ (Ω : Set (Space n)), IsOpen Ω → Ω.Nonempty →
      ¬ IsComplete (H Ω) ∧
      ∀ a ∈ Ω, ∃ (u : ℕ → Data Ω) (f : ℕ → Space n → ℝ),
        (∀ k, u k ∈ H Ω ∧ ContDiff ℝ ∞ (f k) ∧ HasCompactSupport (f k) ∧
          (u k).fst =ᵐ[volume.restrict Ω] f k) ∧
        CauchySeq u ∧ Tendsto (fun k => f k a) atTop atTop ∧
        ¬ ∃ w ∈ H Ω, Tendsto u atTop (nhds w) := by sorry

end

end OMA.S_mo_303313_c2
