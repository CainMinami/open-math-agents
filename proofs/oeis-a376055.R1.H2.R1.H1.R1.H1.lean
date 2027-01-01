import OMAReductions.R_oeis_a376055_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a376055_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a376055_R1_H2_R1_H1_R1.H1
  intro M u x y hu hM h w
  let b := Nat.gcd u (2*x)
  have hb : b ∣ u := Nat.gcd_dvd_left _ _
  have hw : w*b = u := Nat.div_mul_cancel hb
  have wh : w ∣ M := dvd_trans (by exact ⟨b,hw.symm⟩) hM
  have wb : M/w * u = M*b := by
    calc
      _ = M/w * (w*b) := by rw [hw]
      _ = _ := by rw [← Nat.mul_assoc,Nat.div_mul_cancel wh]
  have sum : b ∣ x+y := by
    have bh : x ≡ y [MOD b] := h.of_dvd (hb.trans hM)
    have dv : b ∣ x+x := by rw [← two_mul]; exact Nat.gcd_dvd_right _ _
    exact (Nat.modEq_zero_iff_dvd.mp ((bh.add_left x).symm.trans (Nat.modEq_zero_iff_dvd.mpr dv)))
  have sq : x^2 ≡ y^2 [MOD M*b] := by
    rw [Nat.modEq_iff_dvd] at h ⊢
    push_cast
    have su : (b : ℤ) ∣ (x : ℤ) + y := by exact_mod_cast sum
    rw [sq_sub_sq, mul_comm ((y : ℤ) + x)]
    exact mul_dvd_mul h (by rwa [add_comm])
  rw [← wb] at sq
  refine ⟨wh,(h.of_dvd (Nat.div_dvd_of_dvd wh)).add ?_⟩
  have down (a b : ℕ) (l : a ≤ b) (e : a ≡ b [MOD M/w*u]) :
      a/u ≡ b/u [MOD M/w] := by
    obtain ⟨t,rfl⟩ := (Nat.modEq_iff_exists_eq_add l).mp e
    rw [show M/w*u*t = u*(M/w*t) by ring, Nat.add_div_of_dvd_left (dvd_mul_right u _),
      Nat.mul_div_cancel_left _ hu]
    exact Nat.add_modEq_right.symm.of_dvd (dvd_mul_right _ _)
  rcases le_total (x^2) (y^2) with e|e
  · exact down _ _ e sq
  · exact (down _ _ e sq.symm).symm

