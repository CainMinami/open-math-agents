-- corrects: mo-210144
import Mathlib

/-!
MathOverflow 210144 的无条件估计。每个正因子 d 唯一对应一个候选数 d + 1。
给出逐点双边界，并证明增长速度严格低于问题所比较的指数函数。
-/
namespace OMA.S_mo_210144_c2

open Filter

def P (L : ℕ) : ℕ :=
  ((Nat.lcmUpto L).divisors.filter fun d => Nat.Prime (d + 1)).card

theorem main :
    (∀ L : ℕ, 2 ≤ L →
      Nat.primeCounting (L + 1) ≤ P L ∧
      P L ≤ 2 ^ Nat.primeCounting L * L ^ Nat.sqrt L) ∧
    (∀ᶠ L : ℕ in atTop, (P L : ℝ) ≤ Real.exp (0.99 * L / Real.log L)) := by sorry

end OMA.S_mo_210144_c2
