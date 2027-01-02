import OMAStatements.S_oeis_a340739_c2

open OMA.S_oeis_a340739_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a340739_c2.main) := by
  intro h
  obtain ⟨n, hn, ha⟩ := h 1 le_rfl
  let S := {e : ℕ | 1 ≤ e ∧ f^[e] (x n) < x n}
  change sInf S = 1 at ha
  have hS : S.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty] at ha
    contradiction
  have hm := Nat.sInf_mem hS
  rw [ha] at hm
  have hd : f (x n) < x n := by simpa using hm.2
  have hx : x n % 4 = 3 := by
    unfold x
    split <;> omega
  have hv : padicValNat 2 (3 * x n + 1) = 1 := by
    have hpos : 3 * x n + 1 ≠ 0 := by omega
    have h1 : 2 ^ 1 ∣ 3 * x n + 1 := by rw [pow_one]; omega
    have h2 : ¬ 2 ^ 2 ∣ 3 * x n + 1 := by change ¬ 4 ∣ 3 * x n + 1; omega
    rw [padicValNat_dvd_iff_le hpos] at h1 h2
    omega
  unfold f at hd
  rw [hv, pow_one] at hd
  omega
