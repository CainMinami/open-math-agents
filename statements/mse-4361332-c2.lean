-- corrects: mse-4361332
import Mathlib

/-!
https://math.stackexchange.com/questions/4361332
在正半轴上给出左包络的显式公式。每个非空水平集都有最左点，
包络恰在这些点取相应整数值。多个分量同时跳跃时允许跳过整数。
-/
namespace OMA.S_mse_4361332_c2

noncomputable def T {n : ℕ} (p : Fin (n+1) → ℝ) (x : ℝ) : ℤ :=
  ∑ i, ⌈p i / x⌉

noncomputable def L {n : ℕ} (p : Fin (n+1) → ℝ) (x : ℝ) : ℝ :=
  (T p x : ℝ) - 1 +
    (Finset.univ.sup' Finset.univ_nonempty fun i => p i / (⌈p i / x⌉ : ℝ)) / x

theorem main : ∀ (n : ℕ) (p : Fin (n+1) → ℝ), (∀ i, 0 < p i) →
    ∀ h : ℤ, let level := {x : ℝ | 0 < x ∧ T p x = h}
    (level.Nonempty → ∃ a, IsLeast level a) ∧
    (∀ x : ℝ, 0 < x → (L p x = (h : ℝ) ↔ IsLeast level x)) := by
  sorry

end OMA.S_mse_4361332_c2
