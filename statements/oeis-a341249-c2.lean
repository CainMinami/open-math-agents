-- corrects: oeis-a341249
import Mathlib

/-!
OEIS A341249 (Clark Kimberling), https://oeis.org/A341249
条目的定义与第二项 6 一致，但评论中的全称猜想在该项失效。
保留原猜想并给出其逐项成立的充要条件。
-/
namespace OMA.S_oeis_a341249_c2

noncomputable def s : ℝ := Real.sqrt 2
noncomputable def r : ℝ := 2 + s
noncomputable def a (n : ℕ) : ℤ := ⌊r * (⌊s * n⌋ : ℝ)⌋
noncomputable def err (n : ℕ) : ℝ := r * s * n - (a n : ℝ)

theorem main :
    (¬ ∀ n : ℕ, 1 ≤ n → 1 < err n ∧ err n < 2) ∧
    (a 2 = 6 ∧ 2 < err 2) ∧
    ∀ n : ℕ, 1 ≤ n →
      ((1 < err n ∧ err n < 2) ↔ Int.fract (s * n) < 1 / 2) := by sorry

end OMA.S_oeis_a341249_c2
