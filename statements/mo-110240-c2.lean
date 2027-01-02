-- corrects: mo-110240
import Mathlib

namespace OMA.S_mo_110240_c2

open Set MeasureTheory

/-! Exact real arithmetic. The state holds the current index, two consecutive
masses and the mass already passed. Each extra step computes one recurrence
update. A timeout can be retried with a larger budget. -/
noncomputable def scan (F : ℝ → ℝ → ℝ) (u : ℝ) :
    ℕ → ℕ → ℝ → ℝ → ℝ → Option ℕ
  | 0, _, _, _, _ => none
  | k+1, i, x, y, s =>
    if u < s + x then some i else scan F u k (i+1) y (F x y) (s+x)

def Correct (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ p : ℕ → ℝ, (∀ i, p (i+2) = F (p i) (p (i+1))) →
    (∀ i, 0 ≤ p i) → HasSum p 1 →
    let run := fun u k => scan F u k 0 (p 0) (p 1) 0
    (∀ u ∈ Ico (0 : ℝ) 1, ∃ n, ∀ k, n < k → run u k = some n) ∧
    (∀ n k : ℕ, volume {u ∈ Ico (0 : ℝ) 1 | run u k = some n} =
      if n < k then ENNReal.ofReal (p n) else 0)

theorem main : (∀ F, Correct F) ∧ Correct (fun x y => y^2 + x^3) := by sorry

end OMA.S_mo_110240_c2
