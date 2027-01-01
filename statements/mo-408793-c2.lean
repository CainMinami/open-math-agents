-- corrects: mo-408793
import Mathlib

/-!
# 整系数多项式区域体积的有理格点计数判据

原题 https://mathoverflow.net/questions/408793

对任意实数 a，右侧判据只使用有限有理运算得到的数列及其两重极限。
在每个固定的半开盒 [-m,m)ⁿ 中，以 1/(k+1)² 为步长取格点，
允许每个多项式有 1/(k+1) 的负误差。将通过检验的格点个数除以
每单位体积的格点数，先令 k 趋于无穷，再令 m 趋于无穷。
这个顺序也适用于无界的有限体积区域。判据不要求事先知道边界的测度。
它给出一般充要条件，不单独判定例子 e 是否满足该条件。
-/

namespace OMA.S_mo_408793_c2

open MeasureTheory Filter MvPolynomial
open scoped Topology

def scale (k : ℕ) : ℕ := (k + 1) ^ 2

noncomputable def samples {n : ℕ} (P : Finset (MvPolynomial (Fin n) ℤ)) (m k : ℕ) :
    Finset (Fin n → ℤ) :=
  (Finset.Icc (fun _ => -(m : ℤ) * scale k)
    (fun _ => (m : ℤ) * scale k - 1) : Finset (Fin n → ℤ)).filter fun z =>
      ∀ p ∈ P, -(1 / ((k : ℚ) + 1)) ≤ aeval (fun i => (z i : ℚ) / scale k) p

noncomputable def density {n : ℕ} (P : Finset (MvPolynomial (Fin n) ℤ)) (m k : ℕ) : ℚ :=
  ((samples P m k).card : ℚ) / (scale k : ℚ) ^ n

theorem main : ∀ a : ℝ,
    (0 ≤ a ∧ ∃ n : ℕ, 0 < n ∧ ∃ P : Finset (MvPolynomial (Fin n) ℤ),
      volume {x : Fin n → ℝ | ∀ p ∈ P, 0 ≤ aeval x p} = ENNReal.ofReal a) ↔
    (∃ n : ℕ, 0 < n ∧ ∃ P : Finset (MvPolynomial (Fin n) ℤ), ∃ b : ℕ → ℝ,
      (∀ m, Tendsto (fun k => (density P m k : ℝ)) atTop (𝓝 (b m))) ∧
      Tendsto b atTop (𝓝 a)) := by sorry

end OMA.S_mo_408793_c2
