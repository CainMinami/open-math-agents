-- corrects: mo-265384
import Mathlib

/-!
MathOverflow 265384，Hurwitz ζ 的反射公式与偶数阶的近似误差。
https://mathoverflow.net/questions/265384

原帖列出的 p₅、p₆ 及反射公式均使用 t 倍的生成函数系数。
例如未乘 t 的生成函数首项为 u，二阶导数在零点为 2，而反射公式需要 p₂(t) = 2t。
下式将 1 / (a cot(a u) - 1) 写成正弦与余弦的商以消去零点处的可去奇点。
-/

namespace OMA.S_mo_265384_c2

noncomputable section

open Real HurwitzZeta

def p (k : ℕ) (t : ℝ) : ℂ :=
  let a : ℂ := ↑(Real.sqrt (t - 1))
  (t : ℂ) * iteratedDeriv k (fun u : ℂ =>
    Complex.sin (a * u) / (a * Complex.cos (a * u) - Complex.sin (a * u))) 0

def rhs (k : ℕ) (x : ℝ) : ℂ :=
  ((π : ℂ) * Complex.cot (π * (x : ℂ))) ^ (k + 1) / k.factorial *
    p k (1 / Real.cos (π * x) ^ 2)

def Z (s : ℕ) (x : ℝ) : ℂ := hurwitzZeta x (s : ℂ)

/-- 阶数 s = k + 1 为奇数时得到差，为偶数时得到和。
在原帖的偶数阶例子中，用反射式估计差的相对误差小于百万分之四。 -/
theorem main :
    (∀ (k : ℕ) (x : ℝ), 1 ≤ k → 0 < x → x < 1 → Real.cos (π * x) ≠ 0 →
      rhs k x = Z (k + 1) x + (-1 : ℂ) ^ (k + 1) * Z (k + 1) (1 - x)) ∧
    (let d := Z 6 (1 / 10) - Z 6 (9 / 10)
     let e := rhs 5 (1 / 10) - d
     e = 2 * Z 6 (9 / 10) ∧ 0 < ‖e‖ ∧ ‖e‖ < 4 / 1000000 * ‖d‖) := by
  sorry

end

end OMA.S_mo_265384_c2
