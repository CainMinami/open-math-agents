import OMAReductions.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1_H2_R1
import Mathlib

open OMA.R_oeis_a069748_R1_H1_R1_H3_R2
open OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1

theorem OMA.solution : OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1_H2_R1.H3 := by
  intro R rz rs n N hn len pal cp h x
  have cl := width hn pal
  rw [len] at cl
  have hh : N-h ≤ h := by unfold h; omega
  have hr : R x (N-h) = n / 10^h := by
    unfold x
    rw [← reader_mod rz rs (n%10^h), Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 hh),
      reader_mod rz rs, reader_from_high rz rs pal len (Nat.sub_le _ _),
      show N-(N-h)=h by unfold h; omega]
  have ht := reader_from_high rz rs cp cl (show N ≤ 3*N by omega)
  rw [show 3*N-N = 2*N by omega] at ht
  refine ⟨by rw [hr]; exact (Nat.mod_add_div n (10^h)).symm,ht,?_⟩
  have h₂ := reader_from_high rz rs cp cl (show N+N ≤ 3*N by omega)
  rw [reader_split rz rs,show 3*N-(N+N)=N by omega] at h₂
  have he := congrArg (fun x => x%10^N) h₂
  rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (reader_bound rz rs _ _)] at he
  exact he

