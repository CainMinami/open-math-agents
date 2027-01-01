-- corrects: mo-240470
import Mathlib

/-!
# 置换群中具有交换逐点稳定子的子群
原题 https://mathoverflow.net/questions/240470

对所有合格子群给出统一上界，并给出两族达到下界的子群。
上界取三次方以避免实数舍入。第一族在每个三元块上独立旋转。
第二族允许循环移动等大的块，此时固定一点就排除了非平凡的块移动。
-/

namespace OMA.S_mo_240470_c2

def Admissible (m : ℕ) {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ (a : Fin m ↪ Fin n) (g h : G),
    (∀ i, g.val (a i) = a i) → (∀ i, h.val (a i) = a i) → g * h = h * g

theorem main : ∀ (m n : ℕ), m < n →
    (∀ G : Subgroup (Equiv.Perm (Fin n)), Admissible m G →
      Nat.card G ^ 3 ≤ n.descFactorial m ^ 3 * 3 ^ (n - m)) ∧
    (∃ G : Subgroup (Equiv.Perm (Fin n)), Admissible m G ∧
      Nat.card G = 3 ^ (n / 3)) ∧
    (0 < m → ∀ k d : ℕ, k * d = n →
      ∃ G : Subgroup (Equiv.Perm (Fin n)), Admissible m G ∧
        Nat.card G = k * d ^ k) := by
  sorry

end OMA.S_mo_240470_c2
