-- corrects: mo-263861
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_263861_c2

/-!
用复平面表示带欧氏距离和 Lebesgue 测度的实平面。固定途经点数 k 后，
上下界关于长度 L 和焦距 d 的依赖只差常数因子。当 k = 2 且 L ≥ d 时，
L² (L² - d²) / 256 ≤ V₂ ≤ L² (L² - d²)。
-/

noncomputable def pathLength : (k : ℕ) → ℂ → ℂ → (Fin k → ℂ) → ℝ
  | 0, p, q, _ => dist p q
  | k + 1, p, q, xs => dist p (xs 0) + pathLength k (xs 0) q (fun j => xs j.succ)

noncomputable def hopVolume (k : ℕ) (p q : ℂ) (L : ℝ) : ℝ≥0∞ :=
  volume {xs : Fin k → ℂ | pathLength k p q xs ≤ L}

theorem main : ∀ (k : ℕ), 0 < k → ∀ (p q : ℂ) (L : ℝ),
    let A := L * Real.sqrt (L ^ 2 - dist p q ^ 2)
    ENNReal.ofReal (A / (4 * (k : ℝ) ^ 2)) ^ k ≤ hopVolume k p q L ∧
    hopVolume k p q L ≤ ENNReal.ofReal A ^ k := by sorry

end OMA.S_mo_263861_c2
