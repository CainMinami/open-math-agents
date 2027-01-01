import OMAReductions.R_oeis_a305317_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a305317_R1_H1_R1_H2_R1.H2 := by
  intro t m a ht hem d
  constructor
  · intro h
    have dv := h.trans d
    obtain ⟨x,hx⟩ := OMA.R_oeis_a305317_R1_H1_R1.square_residue a
    obtain ⟨y,hy⟩ := OMA.R_oeis_a305317_R1_H1_R1.square_residue t
    omega
  · apply Nat.coprime_of_dvd'
    intro l hl lm la
    have dt : l ∣ t^2 := (Nat.dvd_add_iff_right (la.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))).mpr
      (lm.trans d)
    have x := dvd_mul_of_dvd_right lm 2
    have y := dvd_mul_of_dvd_right (hl.dvd_of_dvd_pow dt) 3
    rcases hem with eq | eq
    · rw [eq] at x
      exact (Nat.dvd_add_iff_right y).mpr x
    · rw [← eq] at y
      exact (Nat.dvd_add_iff_right x).mpr y

