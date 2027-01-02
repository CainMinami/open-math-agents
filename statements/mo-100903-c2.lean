-- corrects: mo-100903
import Mathlib

/-!
Where does directed random walk hit the boundary of a region?
https://mathoverflow.net/questions/100903

从原点出发，离竖直边界还差 k 时，若 k ≤ 0 即停止，否则读入下一步。
每一步水平位移至少为 1，所以从 k = M 出发读 M 步就足够求出 Y_T。
在独立路径的乘积概率下，(Y_T - M d) / √M 弱收敛到 N(0, σ²)，
其中 d = E[V] / E[U]，σ² = E[(V - d U)²] / E[U]。这也包括 σ² = 0。
-/

namespace OMA.S_mo_100903_c2

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section

def hitY {S : Finset (ℤ × ℤ)} : (n : ℕ) → ℤ → (Fin n → S) → ℤ
  | 0, _, _ => 0
  | n + 1, k, p =>
    if k ≤ 0 then 0
    else (p 0).val.2 + hitY n (k - (p 0).val.1) (fun i => p i.succ)

def mean {S : Finset (ℤ × ℤ)} (μ : PMF S) (f : S → ℝ) : ℝ :=
  ∑ s, (μ s).toReal * f s

def drift {S : Finset (ℤ × ℤ)} (μ : PMF S) : ℝ :=
  mean μ (fun s => s.val.2) / mean μ (fun s => s.val.1)

def varianceRate {S : Finset (ℤ × ℤ)} (μ : PMF S) : ℝ :=
  mean μ (fun s => ((s.val.2 : ℝ) - drift μ * s.val.1) ^ 2) / mean μ (fun s => s.val.1)

def scaledLaw {S : Finset (ℤ × ℤ)} (μ : PMF S) (M : ℕ)
    (walk : PMF (Fin M → S)) : ProbabilityMeasure ℝ :=
  ⟨walk.toMeasure.map (fun p => ((hitY M M p : ℝ) - M * drift μ) / Real.sqrt M),
    Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable⟩

theorem main :
    ∀ (S : Finset (ℤ × ℤ)) (μ : PMF S), (∀ s : S, 0 < s.val.1) →
      ∃ walk : ∀ M : ℕ, PMF (Fin M → S),
        (∀ M p, walk M p = ∏ i, μ (p i)) ∧
        Tendsto (fun M => scaledLaw μ M (walk M)) atTop
          (𝓝 (⟨gaussianReal 0 (varianceRate μ).toNNReal, inferInstance⟩ :
            ProbabilityMeasure ℝ)) := by sorry

end

end OMA.S_mo_100903_c2
