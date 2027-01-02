import OMAReductions.R_oeis_a113702_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a113702_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro F g gl gr correct size d hd
  have divides (i c : ℕ) : 2*c ∣ i*(i+1) ↔ c ∣ i*(i+1)/2 := by
    have ev : 2 ∣ i*(i+1) := by
      rcases Nat.even_or_odd i with h|h
      · exact dvd_mul_of_dvd_left h.two_dvd _
      · obtain ⟨k,hk⟩ := h
        exact dvd_mul_of_dvd_right (show 2 ∣ i+1 by omega) _
    conv_lhs => rw [← Nat.mul_div_cancel' ev]
    exact Nat.mul_dvd_mul_iff_left (by decide : 0<2)
  obtain ⟨lo,hi⟩ := size d hd
  refine ⟨⟨lo,hi,(divides _ _).mpr ?_,?_⟩,?_⟩
  · have h := (correct (g d) lo).2.1
    rwa [gr d] at h
  · intro r _ hrd _ he
    exact hrd.ne (gr.injective he)
  · rintro i ⟨ip,_,div,avail⟩
    by_contra! bad
    obtain ⟨hp,hf,prior⟩ := correct i ip
    rcases lt_trichotomy (F i) d with h|h|h
    · have small := (size (F i) hp).2
      rw [gl i] at small
      exact avail (F i) small h ((divides _ _).mpr hf) (gl i)
    · rw [←h,gl i] at bad
      omega
    · obtain ⟨j,ji,hj⟩ := prior d ((divides _ _).mp div) h
      rw [←hj,gl j] at bad
      omega

