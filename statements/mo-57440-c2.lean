-- corrects: mo-57440
import Mathlib

namespace OMA.S_mo_57440_c2

/-- H(p,q) 的闭邻域由至多改变一个坐标得到。 -/
def Dominates {p q : ℕ} (S : Finset (Fin p → Fin q)) : Prop :=
  ∀ x : Fin p → Fin q, ∃ y ∈ S, ∃ i : Fin p, ∀ j, j ≠ i → x j = y j

/-- MathOverflow 57440 的推广问题。给出所有正维 Hamming 图的球覆盖下界，
并对素数幂字母表刻画能精确达到该界的全部参数。此时支配数恰为
q^p / (p*(q-1)+1)，包括所有 q 元 Hamming 码长度。 -/
theorem main : ∀ p q : ℕ, 0 < p → 2 ≤ q →
    (∀ S : Finset (Fin p → Fin q), Dominates S →
      q ^ p ≤ S.card * (p * (q - 1) + 1)) ∧
    (IsPrimePow q →
      ((∃ S : Finset (Fin p → Fin q), Dominates S ∧
        S.card * (p * (q - 1) + 1) = q ^ p) ↔
        p * (q - 1) + 1 ∣ q ^ p)) := by sorry

end OMA.S_mo_57440_c2
