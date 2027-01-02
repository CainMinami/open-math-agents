import OMAReductions.R_OeisA234694_conjecture_4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset Polynomial

theorem OMA.solution : OMA.R_OeisA234694_conjecture_4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro A B M L
  have hc (S : Finset ℕ) (b : ℕ) :
      (∑ i ∈ S, (X : ℕ[X]) ^ i).coeff b = if b ∈ S then 1 else 0 := by
    simp [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [Finset.prod_ne_zero_iff]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  rw [← Nat.pos_iff_ne_zero, Polynomial.coeff_mul,
      Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · rintro ⟨⟨r,i⟩,h,hp⟩
    have ht : r+i=n+L := by simpa using h
    simp only [hc] at hp
    have ha : r ∈ A := by by_contra hn'; simp [hn'] at hp
    have hb : i ∈ B := by by_contra hn'; simp [hn'] at hp
    exact ⟨r,ha,i,hb,ht⟩
  · rintro ⟨r,hr,i,hi,he⟩
    exact ⟨(r,i),by simp [he],by simp [hc,hr,hi]⟩

