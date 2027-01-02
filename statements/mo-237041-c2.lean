-- corrects: mo-237041
import Mathlib

/-!
原题 https://mathoverflow.net/questions/237041

“闭式”取四则运算与任意次根式的通常代数意义，允许复数中间值。
即使数据全是整数，也存在不能这样从有理数表示的奇异值。
对任意复数据，秩至多为 r 当且仅当存在一组不全为零的 r+1 个系数，
在全部 n+ℓ-r-1 个长度为 r+1 的连续窗口上给出同一齐次线性关系。
下标从零开始，不要求关系的首项或末项系数非零。
-/

namespace OMA.S_mo_237041_c2

open Matrix

def hankel (n ℓ : ℕ) (c : ℕ → ℂ) : Matrix (Fin n) (Fin ℓ) ℂ :=
  Matrix.of fun i j => c (i.val + j.val)

theorem main :
    (∃ (n ℓ : ℕ) (_ : 0 < ℓ) (_ : ℓ < n) (c : ℕ → ℤ) (s : ℝ),
      0 ≤ s ∧
      (let H := hankel n ℓ (fun k => c k)
       (Hᴴ * H).charpoly.IsRoot ((s : ℂ) ^ 2)) ∧
      (s : ℂ) ∉ solvableByRad ℚ ℂ) ∧
    (∀ (n ℓ : ℕ), 0 < ℓ → ℓ < n → ∀ (c : ℕ → ℂ) (r : ℕ), r < ℓ →
      ((hankel n ℓ c).rank ≤ r ↔
        ∃ a : Fin (r + 1) → ℂ, a ≠ 0 ∧
          ∀ i : Fin (n + ℓ - (r + 1)),
            ∑ j : Fin (r + 1), c (i.val + j.val) * a j = 0)) := by sorry

end OMA.S_mo_237041_c2
