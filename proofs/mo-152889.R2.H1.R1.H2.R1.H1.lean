import OMAReductions.R_mo_152889_R2_H1_R1_H2_R1
import Mathlib

open OMA.S_mo_152889

private lemma q1_nonneg (x y z : ℤ) : 0 ≤ Q₁ x y z := by
  unfold Q₁
  have h1 : 0 ≤ (6 * x + y + 2 * z) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (7 * y + z) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ y ^ 2 := sq_nonneg _
  have h4 : 0 ≤ z ^ 2 := sq_nonneg _
  nlinarith

private lemma q2_nonneg (x y z : ℤ) : 0 ≤ Q₂ x y z := by
  unfold Q₂
  have h1 : 0 ≤ (6 * x + 3 * y + z) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (3 * y + z) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ y ^ 2 := sq_nonneg _
  have h4 : 0 ≤ z ^ 2 := sq_nonneg _
  nlinarith

theorem OMA.solution : OMA.R_mo_152889_R2_H1_R1_H2_R1.H1 := by
  intro n hle hodd _ _
  have hneg : n < 0 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  constructor
  · rintro ⟨x, y, z, h⟩
    have := q1_nonneg x y z
    omega
  · rintro ⟨x, y, z, h⟩
    have := q2_nonneg x y z
    omega
