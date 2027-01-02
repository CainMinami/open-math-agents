import OMAStatements.S_mo_507547_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507547_c2.main := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ x₃
    constructor
    · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩
      refine ⟨r, s, t, ⟨x₁ + x₂ + x₃, ?_⟩, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
    · rintro ⟨r, s, t, -, h₁, h₂, h₃⟩
      refine ⟨⟨r, ?_⟩, ⟨s, ?_⟩, ⟨t, ?_⟩⟩
      · nlinarith
      · nlinarith
      · nlinarith
  · intro n₁₂ n₁₃ n₁₄ n₂₃ n₂₄ n₃₄
    constructor
    · rintro ⟨a₁, a₂, a₃, a₄, h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄⟩
      refine ⟨?_, ?_, ⟨a₁ + a₂ + a₃, ?_⟩⟩
      · rw [← h₁₂, ← h₃₄, ← h₁₃, ← h₂₄]; ring
      · rw [← h₁₄, ← h₂₃, ← h₁₃, ← h₂₄]; ring
      · rw [← h₁₂, ← h₁₃, ← h₂₃]; ring
    · rintro ⟨e₁, e₂, k, hk⟩
      refine ⟨k - n₂₃ ^ 2, n₁₂ ^ 2 - k + n₂₃ ^ 2, n₁₃ ^ 2 - k + n₂₃ ^ 2,
        n₁₄ ^ 2 - k + n₂₃ ^ 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ring
      · ring
      · ring
      · linarith
      · linarith
      · linarith
