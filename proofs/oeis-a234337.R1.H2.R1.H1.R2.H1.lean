import OMAReductions.R_oeis_a234337_R1_H2_R1_H1_R2
import Mathlib

open Finset OMA.R_oeis_a234337_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_oeis_a234337_R1_H2_R1_H1_R2.H1 := by
  intro b t z k p hdiv hp hprime ha
  obtain ⟨hp2,hpz⟩ := mem_Icc.mp hp
  have hd : p-1 ∣ k :=
    dvd_trans (Nat.dvd_factorial (by omega) (by omega : p-1 ≤ z)) hdiv
  obtain ⟨hcop,he⟩ := ha
  rw [Nat.mod_eq_zero_of_dvd hd,pow_zero] at he
  have hz := Nat.ModEq.add_left_cancel' 1
    (show 1 + b^(t % (p-1)) ≡ 1 + 0 [MOD p] from he)
  exact hcop (hprime.dvd_of_dvd_pow (Nat.modEq_zero_iff_dvd.mp hz))
