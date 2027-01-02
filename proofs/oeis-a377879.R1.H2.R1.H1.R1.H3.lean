import OMAReductions.R_oeis_a377879_R1_H2_R1_H1_R1
import Mathlib

/-! Arithmetic obstructions to a squared largest prime. -/
open ArithmeticFunction Finset

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_oeis_a377879_R1_H2_R1_H1_R1.H3 := by
  intro B D r h hd hr hh hb hv he
  have hq : (D-1)/h = r+1 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < r-1 by omega)
    have hl : (r+1)*(r-1)+1 = r^2 := by
      have hx := Nat.sub_add_cancel (show 1 ≤ r by omega)
      nlinarith
    omega
  have hD : D = h*(r+1)+1 := by
    have hcancel := Nat.mul_div_cancel' hv
    rw [hq] at hcancel
    omega
  let Φ := r^2+r+1
  have hB : B = h*Φ+r := by rw [hb,hD]; unfold Φ; ring
  have hφ : r < Φ := by unfold Φ; omega
  refine ⟨hD,hB,?_,?_,?_,?_⟩
  · refine ⟨h^2*Φ + h*(2*r+1)+1,?_⟩
    rw [hB]
    unfold Φ
    ring
  · change B / Φ = h
    rw [hB, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < Φ), Nat.div_eq_of_lt hφ,
      zero_add]
  · change B % Φ = r
    rw [hB, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hφ]
  · rw [hB,hD]
    unfold Φ
    nlinarith [Nat.zero_le (h^2*r), Nat.zero_le (h*r)]
