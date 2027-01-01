-- corrects: mo-429595
import Mathlib

/-!
MathOverflow 429595, No-one (CC BY-SA 4.0), https://mathoverflow.net/questions/429595

要求用初等的有限网格计数和取极限证明，避开 Brouwer 不动点定理。
除两个开球包含关系外，明确要求每个内球目标在每种网格精度下的符号证书。
将归一化余项沿半径延拓到立方体，球内的残差就是 A⁻¹(F(x)) - w。
每个网格都要找到一个各分量非正的顶点，并对每一分量给出一步内使其非负的顶点。
证明方法的限制由证明源代码核查。A 是以连续线性等价给出的原点导数。
-/

namespace OMA.S_mo_429595_c2

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def grid {n : ℕ} (p : ℕ) (v : Fin n → Fin (p+1)) : Fin n → ℝ :=
  fun i => ((v i).val : ℝ) / p

noncomputable def residual {n : ℕ} (F : E n → E n) (A : E n ≃L[ℝ] E n)
    (w : E n) (r : ℝ) (u : Fin n → ℝ) : E n :=
  let x : E n := WithLp.toLp 2 (fun i => (2 * u i - 1) * r)
  let z := (r / max r ‖x‖) • x
  x + (A.symm (F z) - z) - w

def GridSigns {n : ℕ} (H : (Fin n → ℝ) → E n) : Prop :=
  ∀ p : ℕ, 0 < p → ∃ v : Fin n → Fin (p+1), ∀ k : Fin n,
    H (grid p v) k ≤ 0 ∧ ∃ b : Fin n → Fin (p+1),
      dist (grid p v) (grid p b) ≤ 1 / (p : ℝ) ∧ 0 ≤ H (grid p b) k

theorem main : ∀ (n : ℕ) (F : E n → E n) (A : E n ≃L[ℝ] E n),
    Continuous F → F 0 = 0 → HasFDerivAt F (A : E n →L[ℝ] E n) 0 →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      A '' Metric.ball 0 ((1 - ε) * δ) ⊆ F '' Metric.ball 0 δ ∧
      F '' Metric.ball 0 δ ⊆ A '' Metric.ball 0 ((1 + ε) * δ) ∧
      ∀ w ∈ Metric.ball (0 : E n) ((1 - ε) * δ),
        GridSigns (residual F A w ((1 - ε / 2) * δ)) := by sorry

end OMA.S_mo_429595_c2

