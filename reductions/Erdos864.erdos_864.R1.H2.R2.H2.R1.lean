import OMAReductions.R_Erdos864_erdos_864_R1_H2_R2

-- Reduction Erdos864.erdos_864.R1.H2.R2.H2.R1 of step Erdos864.erdos_864.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos864_erdos_864_R1_H2_R2_H2_R1

open Finset
open scoped Pointwise Classical
open OMA.R_Erdos864_erdos_864_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ A : Finset ℕ, A ⊆ Icc 1 N →
    (∀ C : Finset ℕ, C ⊆ Icc 1 N →
      (∃ s : ℕ, ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C,
        a ≤ b → c ≤ d → a+b = c+d → (a,b) ≠ (c,d) → a+b = s) → C.card ≤ A.card) →
    ∀ s : ℕ, (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a+b = c+d → (a,b) ≠ (c,d) → a+b = s) →
    (∀ q : ℕ, 0 < q → 2*m^2*A.card*q ≤ N →
      ∃ u : ℕ, A.card < u ∧ u < 2*m*A.card ∧
        4*u + 2*A.card < 3 * (∑ j ∈ range u,
          (A.filter (fun a => a + q*(j+1) ∈ A)).card)) →
    ∃ B : Finset ℕ, B ⊆ A ∧ 2*m*A.card ≤ (2*m+1)*B.card ∧
    ∃ (T : Finset ℕ) (w : ℕ → ℝ), ∑ i ∈ T, w i = 1 ∧
      (B + T).card ≤ 2*N ∧
      6*(m : ℝ)*B.card*(∑ i ∈ T, (w i)^2) ≤ 1 ∧
      let edge := fun i j : ℕ =>
        let d := Nat.dist i j
        if i = j then (0 : ℝ)
        else if ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ a+d ∈ B ∧ b+d ∈ B ∧ s = a+b+d then 1
        else if ∃ a ∈ B, a+d ∈ B then 0 else -1
      3*(m : ℝ)*(B + T).card*(1 + ∑ i ∈ T, ∑ j ∈ T, w i * w j * edge i j) ≤
        (4*(m : ℝ)+1)*N

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ A : Finset ℕ, A ⊆ Icc 1 N →
    (∀ C : Finset ℕ, C ⊆ Icc 1 N →
      (∃ s : ℕ, ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C,
        a ≤ b → c ≤ d → a+b = c+d → (a,b) ≠ (c,d) → a+b = s) → C.card ≤ A.card) →
    ∀ s : ℕ, (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a+b = c+d → (a,b) ≠ (c,d) → a+b = s) →
    (∀ q : ℕ, 0 < q → 2*m^2*A.card*q ≤ N →
      ∃ u : ℕ, A.card < u ∧ u < 2*m*A.card ∧
        4*u + 2*A.card < 3 * (∑ j ∈ range u,
          (A.filter (fun a => a + q*(j+1) ∈ A)).card)) →
    ∃ B : Finset ℕ, B ⊆ A ∧ 2*m*A.card ≤ (2*m+1)*B.card ∧
    ∃ (T : Finset ℕ) (w : ℕ → ℝ), ∑ i ∈ T, w i = 1 ∧
      (B + T).card ≤ 2*N ∧
      6*(m : ℝ)*B.card*(∑ i ∈ T, (w i)^2) ≤ 1 ∧
      let edge := fun i j : ℕ =>
        let d := Nat.dist i j
        if i = j then (0 : ℝ)
        else if ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ a+d ∈ B ∧ b+d ∈ B ∧ s = a+b+d then 1
        else if ∃ a ∈ B, a+d ∈ B then 0 else -1
      3*(m : ℝ)*(B + T).card*(1 + ∑ i ∈ T, ∑ j ∈ T, w i * w j * edge i j) ≤
        (4*(m : ℝ)+1)*N

theorem main : H1 → H2 →
    OMA.R_Erdos864_erdos_864_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_Erdos864_erdos_864_R1_H2_R2_H2_R1
