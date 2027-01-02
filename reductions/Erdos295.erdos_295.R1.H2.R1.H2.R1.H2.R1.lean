import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1_H2_R1

-- Reduction Erdos295.erdos_295.R1.H2.R1.H2.R1.H2.R1 of step Erdos295.erdos_295.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R1_H2_R1

open Filter Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (A : ℕ), A % 2 = 0 → ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (a : Fin m → ℕ),
    N ≤ m + 1 → StrictMono a → (∀ i, N ≤ a i) →
    (N : ℚ) * ((∑ i : Fin (m+2), 1 / ((N+i.val : ℕ) : ℚ)) - 1) ≤ A →
    N * (Finset.univ.filter fun i => N+m-1 < a i).card ^ 2 ≤
      A * ((N+m-1) * ((N+m-1) + (Finset.univ.filter fun i => N+m-1 < a i).card)) →
    ∀ q z : ℕ, N ≤ q → (∀ i, a i < q) → q < z →
      1 - ∑ i, 1 / (a i : ℚ) = 1 / (q : ℚ) + 1 / (z : ℚ) → False

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : ℕ), A % 2 ≠ 0 → ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (a : Fin m → ℕ),
    N ≤ m + 1 → StrictMono a → (∀ i, N ≤ a i) →
    (N : ℚ) * ((∑ i : Fin (m+2), 1 / ((N+i.val : ℕ) : ℚ)) - 1) ≤ A →
    N * (Finset.univ.filter fun i => N+m-1 < a i).card ^ 2 ≤
      A * ((N+m-1) * ((N+m-1) + (Finset.univ.filter fun i => N+m-1 < a i).card)) →
    ∀ q z : ℕ, N ≤ q → (∀ i, a i < q) → q < z →
      1 - ∑ i, 1 / (a i : ℚ) = 1 / (q : ℚ) + 1 / (z : ℚ) → False

theorem main : H1 → H2 →
    OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A
  by_cases hc : A % 2 = 0
  · exact @h1 A hc
  · exact @h2 A hc

end OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R1_H2_R1
