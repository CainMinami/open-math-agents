-- corrects: oeis-a383229
import Mathlib

/-!
OEIS A383229, Jwalin Bhatt's conjecture on successive record indices.
https://oeis.org/A383229
-/
namespace OMA.S_oeis_a383229_c2

def IsRecordLow (k : ℕ) : Prop :=
  ∀ j < k, |Real.sin (k : ℝ)| ^ k < |Real.sin (j : ℝ)| ^ j

/-- Consecutive numerators (p_{n-1}, p_n) of the regular continued fraction
of π. The initial 1 is only a recurrence seed. The stream starts at a₁. -/
inductive PiNumerators : ℕ → ℕ → ℕ → Prop
  | start : PiNumerators 0 1 ⌊Real.pi⌋₊
  | step {n u v a : ℕ} {t : GenContFract.Pair ℝ} :
      PiNumerators n u v →
      (GenContFract.of Real.pi).s.get? n = some t →
      0 < a → (a : ℝ) = t.b →
      PiNumerators (n + 1) v (u + a * v)

/-- Take p_n for n ≥ 0 or an intermediate numerator p_{n-1} + c p_n
with 1 ≤ c < a_{n+1}. -/
def IsPiConvOrSemiconvNum (p : ℕ) : Prop :=
  ∃ n u v, PiNumerators n u v ∧
    (p = v ∨ ∃ (t : GenContFract.Pair ℝ) (c : ℕ),
      (GenContFract.of Real.pi).s.get? n = some t ∧
      0 < c ∧ (c : ℝ) < t.b ∧ p = u + c * v)

theorem main :
    ∀ k₁ k₂ : ℕ, k₁ < k₂ → IsRecordLow k₁ → IsRecordLow k₂ →
      (∀ j : ℕ, k₁ < j → j < k₂ → ¬ IsRecordLow j) →
      ∃ m p : ℕ, 0 < m ∧ IsPiConvOrSemiconvNum p ∧ k₂ - k₁ = m * p := by
  sorry

end OMA.S_oeis_a383229_c2
