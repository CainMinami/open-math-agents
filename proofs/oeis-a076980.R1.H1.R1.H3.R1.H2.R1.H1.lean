import OMAReductions.R_oeis_a076980_R1_H1_R1_H3_R1_H2_R1

/- The integer scaling chooses an exponent m. Both inequalities are
checked exactly at every k, so no rounding hypothesis is needed. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private lemma checks : (List.range 300).all (fun i =>
      let k := i+301
      let m := 10479516371*k/10000000000
      decide (9^m + m^9 < 10^k ∧ 10^k+k^10 ≤ 9^(m+1))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a076980_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro k y hk hu _ _ _ _ _ h
  have ha := List.all_eq_true.mp checks (k-301) (List.mem_range.mpr (by omega))
  let m := 10479516371*k/10000000000
  dsimp only at ha
  rw [Nat.sub_add_cancel (by omega : 301 ≤ k)] at ha
  have pair : 9^m + m^9 < 10^k ∧ 10^k+k^10 ≤ 9^(m+1) := of_decide_eq_true ha
  have hy : m < y := by
    by_contra! he
    exact pair.1.not_ge (h.trans (Nat.add_le_add
      (Nat.pow_le_pow_right (by decide) he) (Nat.pow_le_pow_left he _)))
  exact pair.2.trans ((Nat.pow_le_pow_right (by decide) hy).trans (Nat.le_add_right _ _))
