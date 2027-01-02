-- corrects: mo-193485
import Mathlib

/-!
固定任意正半径 r，令维数 d 趋于无穷。覆盖全部二元顶点所需的欧氏闭球
最少个数为 Θ(2^d / d^⌊r²⌋)。下界对任意实数球心的有限覆盖成立，
上界由一个具体覆盖给出。距离条件用欧氏距离的平方表示。
原题 https://mathoverflow.net/questions/193485
-/
namespace OMA.S_mo_193485_c2

noncomputable def coord (b : ZMod 2) : ℝ := if b = 0 then 0 else 1

def Covers {d : ℕ} (r : ℝ) (C : Finset (Fin d → ℝ)) : Prop :=
  ∀ x : Fin d → ZMod 2, ∃ c ∈ C, ∑ i, (coord (x i) - c i)^2 ≤ r^2

theorem main : ∀ r : ℝ, 0 < r →
    ∃ A B D : ℕ, 0 < A ∧ 0 < B ∧ ∀ d : ℕ, D ≤ d →
      (∀ C : Finset (Fin d → ℝ), Covers r C →
        2^d ≤ A * d^⌊r^2⌋₊ * C.card) ∧
      (∃ C : Finset (Fin d → ℝ), Covers r C ∧
        C.card * d^⌊r^2⌋₊ ≤ B * 2^d) := by sorry

end OMA.S_mo_193485_c2
