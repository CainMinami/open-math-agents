-- corrects: oeis-a001954
import Mathlib

/-!
Kimberling's conjecture shared by https://oeis.org/A001954, A001953 and
A049473 uses a(n) from A049473. All three sequences start at index zero.
The shifted infinite sum is the remainder of ζ(3) after m terms.
-/
namespace OMA.S_oeis_a001954_c2

open Real

noncomputable def a (n : ℕ) : ℕ := ⌊(n : ℝ) / √2 + 1 / 2⌋₊

noncomputable def s (m : ℕ) : ℝ := ∑' j : ℕ, 1 / ((m : ℝ) + j + 1)^3

noncomputable def A001954 (k : ℕ) : ℕ := ⌊((k : ℝ) + 1 / 2) * (2 + √2)⌋₊
noncomputable def A001953 (k : ℕ) : ℕ := ⌊((k : ℝ) + 1 / 2) * √2⌋₊

theorem main :
    (∀ n : ℕ, 1 ≤ n → s (a n) < 1 / (n : ℝ)^2 ∧ 1 / (n : ℝ)^2 < s (a n - 1)) ∧
    (∀ n : ℕ, let d := a (n+1) - a n
              (d = 0 ∨ d = 1) ∧ (d = 0 ↔ ∃ k, A001954 k = n) ∧
                (d = 1 ↔ ∃ k, A001953 k = n)) := by sorry

end OMA.S_oeis_a001954_c2
