import OMAReductions.R_OeisA253187_conjecture_2_R1_H2_R1_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_OeisA253187_conjecture_2_R1_H2_R1_H1_R1.H1 := by
  intro k hk z
  let q := ((k : ℤ) - 2) * z^2 - ((k : ℤ) - 4) * z
  have hsq : z ≤ z^2 := by
    rcases le_or_gt z 0 with h | h
    · exact h.trans (sq_nonneg z)
    · nlinarith [show 1 ≤ z by omega]
  have hsq' : -z ≤ z^2 := by
    rcases le_or_gt 0 z with h | h
    · exact (neg_nonpos.mpr h).trans (sq_nonneg z)
    · nlinarith [show z ≤ -1 by omega]
  have hk' : (4 : ℤ) ≤ k := by omega
  have hmin : 2 * (z.natAbs : ℤ) ≤ q := by
    unfold q
    have h := mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hsq)
    rw [Int.natCast_natAbs]
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      nlinarith
    · rw [abs_of_nonpos hz]
      nlinarith
  have hd : 2 ∣ q := by
    have he : 2 ∣ z * (z-1) := by
      obtain ⟨t, ht⟩ : ∃ t : ℤ, z = 2*t ∨ z = 2*t+1 := ⟨z/2,by omega⟩
      rcases ht with rfl | rfl
      · exact ⟨t*(2*t-1),by ring⟩
      · exact ⟨(2*t+1)*t,by ring⟩
    rw [show q = ((k : ℤ)-2)*(z*(z-1)) + 2*z by unfold q; ring]
    exact dvd_add (dvd_mul_of_dvd_right he _) (dvd_mul_right _ _)
  have he : 2 * (Nat.generalizedPolygonalNumber k z : ℤ) = q := by
    rw [Nat.generalizedPolygonalNumber, if_pos (show 3 ≤ k by omega)]
    change 2 * ((q/2).toNat : ℤ) = q
    omega
  refine ⟨by omega, he, ?_⟩
  intro hz
  by_cases h0 : z = 0
  · simp [h0]
  have hu : (((k-2) * z.toNat * (z.toNat-1) : ℕ) : ℤ) = q - 2*z := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ k),
      Nat.cast_sub (by omega : 1 ≤ z.toNat),Int.toNat_of_nonneg hz]
    unfold q
    push_cast
    ring
  unfold Nat.polygonalNumber
  omega
