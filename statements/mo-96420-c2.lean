-- corrects: mo-96420
import Mathlib

/-!
Commutative quantale (Q,+) with a binary operation distributing over +,
https://mathoverflow.net/questions/96420
Credit: @pankajarm
Partial answer: which natural axioms the motivating example `([0,∞], +, ·)` satisfies. In Flagg's
convention `[0,∞]` is ordered by `≥`, so a quantale join is an infimum for the usual order.
Proved on `ℝ≥0∞`: `·` distributes over `+`; `+` distributes over arbitrary infima (the quantale
law); `·` distributes over arbitrary suprema; `a · inf S = inf (a · S)` for finite `a` and nonempty
`S`; but `·` is NOT a quantale multiplication for Flagg's order: the law fails for `a = ∞`,
`S = (0, ∞]` and for `a = 0`, `S = ∅`. A general axiomatization is not covered.
-/

namespace OMA.S_mo_96420_c2

open scoped ENNReal

theorem main :
    (∀ a b c : ℝ≥0∞, a * (b + c) = a * b + a * c) ∧
    (∀ (a : ℝ≥0∞) (S : Set ℝ≥0∞), a + sInf S = ⨅ b ∈ S, a + b) ∧
    (∀ (a : ℝ≥0∞) (S : Set ℝ≥0∞), a * sSup S = ⨆ b ∈ S, a * b) ∧
    (∀ (a : ℝ≥0∞) (S : Set ℝ≥0∞), a ≠ ∞ → S.Nonempty → a * sInf S = ⨅ b ∈ S, a * b) ∧
    (∞ * sInf (Set.Ioi 0) ≠ ⨅ b ∈ Set.Ioi (0 : ℝ≥0∞), ∞ * b) ∧
    ((0 : ℝ≥0∞) * sInf ∅ ≠ ⨅ b ∈ (∅ : Set ℝ≥0∞), 0 * b) := by
  sorry

end OMA.S_mo_96420_c2
