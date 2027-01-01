import OMAReductions.R_oeis_a260406_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
A finite kernel check over the 75 values 76 ≤ m ≤ 150: for every even m there,
m^4 - 1 does not divide 2^m - 1 (in particular not at m = 128). Hence the conjunction
m^2 - 1 ∣ 2^m - 1 ∧ m^4 - 1 ∣ 2^m - 1 fails for every even m in the interval.
-/

namespace Aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem table :
    (List.range 75).all (fun k => decide ((76 + k) % 2 ≠ 0 ∨
      ¬ ((76 + k) ^ 4 - 1 ∣ 2 ^ (76 + k) - 1))) = true := by
  decide +kernel

end Aux

theorem OMA.solution :
    OMA.R_oeis_a260406_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro m hlo hle heven hpow hconj
  have hk : m - 76 ∈ List.range 75 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp Aux.table (m - 76) hk
  have h' : (76 + (m - 76)) % 2 ≠ 0 ∨
      ¬ ((76 + (m - 76)) ^ 4 - 1 ∣ 2 ^ (76 + (m - 76)) - 1) := of_decide_eq_true h
  have hm : 76 + (m - 76) = m := by omega
  rw [hm] at h'
  rcases h' with hodd | hndvd
  · obtain ⟨j, rfl⟩ := heven
    have h2 : (j + j) % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨j, by ring⟩
    omega
  · exact hndvd hconj.2
