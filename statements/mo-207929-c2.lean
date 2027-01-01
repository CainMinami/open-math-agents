-- corrects: mo-207929
import Mathlib

/-!
[MathOverflow 207929](https://mathoverflow.net/questions/207929)

对每个固定的误差，给出适用于所有奇阶有限交换群的对数下界。
在原题允许的误差范围内，不能普遍地把这个下界提高到超对数级。
事实上，对每个 3/4 ≤ ε < 1，任意大的三元向量空间中都有对数大小的例子。
小误差下能否加强下界仍待研究。计数保留零公差，空集的两种密度均约定为零。
-/

namespace OMA.S_mo_207929_c2

open Finset

noncomputable def density {G : Type} [AddCommGroup G] [DecidableEq G]
    (S D : Finset G) : ℝ :=
  (∑ d ∈ D, ((S.filter fun x => x + d ∈ S ∧ x + d + d ∈ S).card : ℝ)) /
    ((S.card : ℝ) * D.card)

def Approximates {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ε : ℝ) (D : Finset G) : Prop :=
  D.Nonempty ∧ ∀ S : Finset G, |density S univ - density S D| ≤ ε

theorem main :
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
        Odd (Fintype.card G) → ∀ D : Finset G, Approximates ε D →
          c * Real.log (Fintype.card G) ≤ (D.card : ℝ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 3/4 ≤ ε → ε < 1 → ∀ N : ℕ,
      ∃ n : ℕ, N < Fintype.card (Fin n → ZMod 3) ∧ Odd (Fintype.card (Fin n → ZMod 3)) ∧
        ∃ D : Finset (Fin n → ZMod 3), Approximates ε D ∧
          (D.card : ℝ) ≤ C * Real.log (Fintype.card (Fin n → ZMod 3))) := by sorry

end OMA.S_mo_207929_c2
