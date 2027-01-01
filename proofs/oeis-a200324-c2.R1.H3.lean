import OMAReductions.R_oeis_a200324_c2_R1

open OMA.S_oeis_a200324_c2 Filter

theorem OMA.solution : OMA.R_oeis_a200324_c2_R1.H3 := by
  intro M
  filter_upwards [eventually_ge_atTop ((5*M)^2)] with n hn
  have mono : StrictMono prime := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
  have le : (5*M)^2 ≤ prime n := hn.trans (mono.id_le n)
  rw [pow_two, ← Nat.le_sqrt] at le
  let r := (prime n).sqrt
  refine ⟨r/5,by unfold r; omega,?_,?_⟩
  · rw [pow_two, ← Nat.le_sqrt]
    unfold r
    omega
  · rw [pow_two]
    have h : r.succ ≤ 5 * (r/5+1) := by omega
    exact (Nat.lt_succ_sqrt _).trans_le (Nat.mul_le_mul h h)

