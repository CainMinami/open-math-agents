import OMAStatements.S_oeis_a255746

/-!
# A255746 via two linear forms

Source: https://oeis.org/A255746
Credit: @thatoneguy006
Statement: @LAPRAI

The residue 21 modulo 30 assigns a factor 3 to the first number and
a factor 5 to the second. The remaining linear forms have products
35 and 187 at t = 0 and 1, which have no prime divisor in common.
At t = 0 the second number is a square. We use only positive t
for the final construction. The simultaneous prime values needed
in the last step are a special case of Dickson's conjecture.
-/

namespace OMA.R_oeis_a255746_R1

open OMA.S_oeis_a255746

/-- Relate the squarefree and multiplicity tests to the two factors. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → IsSqfSemiprime (p * q)

/-- A local test using just two inputs, independent of the prime. -/
def H2 : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∃ t : ℕ, t ≤ 1 ∧ ¬ ℓ ∣ (10*t+7)*(6*t+5)

/-- Dickson's implication for the remaining cofactors. -/
def H3 : Prop :=
  (∀ ℓ : ℕ, ℓ.Prime → ∃ t : ℕ, ¬ ℓ ∣ (10*t+7)*(6*t+5)) →
  ∀ B : ℕ, ∃ t : ℕ, B < t ∧ (10*t+7).Prime ∧ (6*t+5).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a255746.main := by
  intro pair test dickson
  have admissible : ∀ ℓ : ℕ, ℓ.Prime → ∃ t : ℕ, ¬ ℓ ∣ (10*t+7)*(6*t+5) := by
    intro ℓ hℓ
    obtain ⟨t, _, ht⟩ := test ℓ hℓ
    exact ⟨t, ht⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t, ht, hp, hq⟩ := dickson admissible B
  refine ⟨30 * t + 21, ⟨?_, ?_⟩, by omega⟩
  · rw [show 30 * t + 21 = 3 * (10 * t + 7) by ring]
    exact pair _ _ (by decide) hp (by omega)
  · rw [show 30 * t + 21 + 4 = 5 * (6 * t + 5) by ring]
    exact pair _ _ (by decide) hq (by omega)

end OMA.R_oeis_a255746_R1
