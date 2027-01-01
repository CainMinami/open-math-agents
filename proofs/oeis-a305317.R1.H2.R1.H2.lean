import OMAReductions.R_oeis_a305317_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a305317_R1_H2_R1.H2 := by
  intro m N a hm e d
  have unit (r : ℕ) (pr : r.Prime) (dv : r ∣ N) : ¬ r ∣ m := by
    intro rm
    have rm' := dvd_mul_of_dvd_right rm 3
    have two : r ∣ 2 := by
      rcases e with h|h
      · rw [h] at dv
        exact (Nat.dvd_add_iff_right rm').mpr dv
      · rw [← h] at rm'
        exact (Nat.dvd_add_iff_right dv).mpr rm'
    rcases (Nat.dvd_prime Nat.prime_two).mp two with h|h
    · exact pr.ne_one h
    · rw [h] at rm
      omega
  constructor
  · apply Nat.coprime_of_dvd'
    intro r pr dv da
    have sq : r ∣ m^2 := (Nat.dvd_add_iff_right (da.trans
      (dvd_pow_self a (by decide : 2 ≠ 0)))).mpr (dv.trans d)
    exact (unit r pr dv (pr.dvd_of_dvd_pow sq)).elim
  · intro r pr dv
    let _ : Fact r.Prime := ⟨pr⟩
    have nz : (m : ZMod r) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact unit r pr dv
    have z : (a : ZMod r)^2 + (m : ZMod r)^2 = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff _ r).mpr (dv.trans d)
    have := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' nz (eq_neg_of_add_eq_zero_left z)
    have even : r ≠ 2 := by rintro rfl; omega
    have := pr.eq_two_or_odd
    omega

