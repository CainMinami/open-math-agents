-- corrects: mo-271853
import Mathlib

/-!
# 谱范数下的最佳标量逼近

Conner DiPaolo, Best Approximation in Operator/non-Frobenius Norm
https://mathoverflow.net/questions/271853 (CC BY-SA 3.0)

原题允许给出高效算法，未指定计算模型与近似标准。这里按精确目标值的比较次数
衡量效率，另用两个输入的谱范数确定尺度。对每个精度 k，同一比较策略必须适用于
任意尺寸和任意输入，目标值的加性误差至多为零点函数值的 2⁻ᵏ 倍。
第二问考察 Frobenius 投影能否保证与维数无关的近似比。
-/

namespace OMA.S_mo_271853_c2
open scoped Matrix.Norms.L2Operator

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
abbrev Strategy := (ℂ → ℝ) → ℂ

/-- 固定点无需比较。分支先求两个试探点，比较一次目标值，然后只执行选中的分支。 -/
inductive Within : ℕ → Strategy → Prop where
  | fixed (z : ℂ) : Within 0 (fun _ => z)
  | compare {i j : ℕ} {p q l r : Strategy} :
      Within i p → Within i q → Within j l → Within j r →
      Within (2*i + 1 + j) (fun f => if f (p f) ≤ f (q f) then l f else r f)

noncomputable def radius {m n : ℕ} (X Y : Mat m n) : ℝ := 2 * ‖X‖ / ‖Y‖

noncomputable def objective {m n : ℕ} (X Y : Mat m n) (z : ℂ) : ℝ :=
  ‖X - z • Y‖

noncomputable def frobeniusCoeff {m n : ℕ} (X Y : Mat m n) : ℂ :=
  (∑ i, ∑ j, star (Y i j) * X i j) / ((∑ i, ∑ j, ‖Y i j‖^2 : ℝ) : ℂ)

/-- 策略只访问缩放后的目标函数。若 Y 为零，目标恒定，取零即可。 -/
noncomputable def estimate {m n : ℕ} (A : Strategy) (X Y : Mat m n) : ℂ :=
  A (fun z => objective X Y (z * (radius X Y : ℂ))) * (radius X Y : ℂ)

theorem main :
    (∃ (C : ℕ) (A : ℕ → Strategy),
      (∀ k : ℕ, ∃ d ≤ C * (k+1)^2, Within d (A k)) ∧
      ∀ (m n : ℕ) (X Y : Mat m n), ∃ z : ℂ,
        (∀ w : ℂ, objective X Y z ≤ objective X Y w) ∧
        ∀ k : ℕ, objective X Y (estimate (A k) X Y) ≤
          objective X Y z + ‖X‖ / 2^k) ∧
    (¬ ∃ K : ℝ, 0 ≤ K ∧ ∀ (m n : ℕ) (X Y : Mat m n) (z : ℂ),
      objective X Y (frobeniusCoeff X Y) ≤ K * objective X Y z) := by sorry

end OMA.S_mo_271853_c2
