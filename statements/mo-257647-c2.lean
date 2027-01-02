-- corrects: mo-257647
import Mathlib

/-!
这里 c n 表示原题的 c₂ₙ。若乘以 (2n)! 后的系数是同一非负离散测度的
偶次矩，则函数在实轴上的模以常数项为上界。频率无需有界。
https://mathoverflow.net/questions/257647
-/

namespace OMA.S_mo_257647_c2

theorem main : ∀ (c : ℕ → ℝ) (f : ℂ → ℂ),
    (∀ n, 0 ≤ c n) → Differentiable ℂ f →
    (∀ z : ℂ, HasSum (fun n : ℕ => (-1 : ℂ)^n * (c n : ℂ) * z^(2*n)) (f z)) →
    (∃ w t : ℕ → ℝ, (∀ k, 0 ≤ w k) ∧
      ∀ n : ℕ, HasSum (fun k => w k * t k ^ (2*n)) (c n * (2*n).factorial)) →
    ∀ x : ℝ, ‖f x‖ ≤ c 0 := by sorry

end OMA.S_mo_257647_c2
