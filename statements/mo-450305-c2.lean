-- corrects: mo-450305
import Mathlib

/-!
# 两个余弦之差的最大绝对值

https://mathoverflow.net/questions/450305

约去最大公因数后，若两频率奇偶不同（包括一个频率为零），最大值为 2。
若两频率均为奇数，则用严格递增方程在指定区间的唯一根直接给出最大值。
-/

namespace OMA.S_mo_450305_c2

open Real Set

noncomputable def M (p q : ℕ) : ℝ :=
  sSup ((fun x : ℝ => |cos (2 * p * π * x) - cos (2 * q * π * x)|) '' Icc 0 1)

def root (a b : ℕ) (t : ℝ) : Prop :=
  t ∈ Icc 0 (1 / (a : ℝ)) ∧
    a * arcsin (a * t) + b * arcsin (b * t) = π

theorem main : ∀ p q : ℕ, p ≠ q →
    let a := max p q / Nat.gcd p q
    let b := min p q / Nat.gcd p q
    (Even a ∨ Even b → M p q = 2) ∧
    (Odd a → Odd b →
      (∃! t : ℝ, root a b t) ∧
      ∀ t : ℝ, root a b t →
        M p q = √(1 - (a * t) ^ 2) + √(1 - (b * t) ^ 2) ∧ M p q < 2) := by sorry

end OMA.S_mo_450305_c2
