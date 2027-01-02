-- corrects: mo-335696
import Mathlib

/-!
在任意 d + 3 维空间中，半径 R 的球面与任意仿射超平面的交集
至多含有 O(R^(d + ε)) 个格点。隐含常数仅依赖 d 和 ε。
球面有界，故交集中的格点集有限。这里对其任意有限子集陈述同一上界。
https://mathoverflow.net/questions/335696
-/
namespace OMA.S_mo_335696_c2

theorem main : ∀ (d : ℕ) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 1 ≤ R →
      ∀ (α : Fin (d + 3) → ℝ), α ≠ 0 → ∀ (n : ℝ)
        (S : Finset (Fin (d + 3) → ℤ)),
        (∀ x ∈ S, (∑ i, (x i : ℝ) ^ 2) = R ^ 2 ∧
          (∑ i, α i * (x i : ℝ)) = n) →
        (S.card : ℝ) ≤ C * R ^ d * R ^ ε := by sorry

end OMA.S_mo_335696_c2
