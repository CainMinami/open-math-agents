import OMAReductions.R_oeis_a277581_R1_H2_R1
import Mathlib

open Finset Polynomial

theorem OMA.solution : OMA.R_oeis_a277581_R1_H2_R1.H1 := by
  intro A t
  have hc (b : ℕ) : (∑ i ∈ A, (X : ℕ[X]) ^ i).coeff b = if b ∈ A then 1 else 0 := by
    simp [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [sq, Polynomial.coeff_mul, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · rintro ⟨⟨i,j⟩,h,hp⟩
    have ht : i + j = t := by simpa using h
    simp only [hc] at hp
    have hi : i ∈ A := by by_contra hn; simp [hn] at hp
    have hj : j ∈ A := by by_contra hn; simp [hn] at hp
    exact ⟨i,hi,j,hj,ht⟩
  · rintro ⟨i,hi,j,hj,he⟩
    exact ⟨(i,j),by simp [he],by simp [hc,hi,hj]⟩

