import OMAStatements.S_oeis_a103290_c2

open OMA.S_oeis_a103290_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a103290_c2.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => decide
    | k + 5 =>
      rw [a]
      have h₀ := ih k (by omega)
      have h₁ := ih (k + 1) (by omega)
      have h₂ := ih (k + 2) (by omega)
      have h₃ := ih (k + 3) (by omega)
      have h₄ := ih (k + 4) (by omega)
      push_cast at h₁ h₂ h₃ h₄ ⊢
      linear_combination 5 * h₄ - 10 * h₃ + 10 * h₂ - 5 * h₁ + h₀
