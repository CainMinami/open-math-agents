import OMAReductions.R_oeis_a097588_R1_H2_R1_H3_R2
import Mathlib

open Finset

private theorem recoverD (M p q r : ℕ) (hp : p < q) (hw : q-p < 2*r)
    (hm : q ≤ M) (ho : Odd (M-q)) (hd : r ∣ M-q) :
    p+(M-p-r)%(2*r) = q := by
  obtain ⟨k,hk⟩ := hd
  have hkd : k ∣ M-q := by rw [hk]; exact dvd_mul_left _ _
  obtain ⟨u,hu⟩ := ho.of_dvd_nat hkd
  have he : M-p-r = q-p+(2*r)*u := by
    rw [hu,mul_add,mul_one,← mul_assoc,mul_comm r 2] at hk
    omega
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hw]
  omega

theorem OMA.solution : OMA.R_oeis_a097588_R1_H2_R1_H3_R2.H2 := recoverD
