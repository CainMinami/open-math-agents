import OMAStatements.S_mo_217813_c2

open OMA.S_mo_217813_c2

private theorem sizes (i : ℕ) :
    2 ≤ Nat.nth Nat.Prime i ∧ Nat.nth Nat.Prime i ≤ 2 ^ (i+1) := by
  induction i with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ i ih =>
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul
      (Nat.nth Nat.Prime i) (by omega)
    have up : Nat.nth Nat.Prime (i+1) ≤ p := by
      by_contra! h
      exact (not_le.mpr hlt) (Nat.le_nth_of_lt_nth_succ h hp)
    constructor
    · exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i+1)).two_le
    · rw [pow_succ _ (i+1), mul_comm]
      exact up.trans (hle.trans (Nat.mul_le_mul_left 2 ih.2))

theorem OMA.solution : type_of% @OMA.S_mo_217813_c2.main := by
  rintro ⟨C, H⟩
  refine ⟨C, ?_⟩
  intro n hn
  have lo : 2 ≤ P n := by
    obtain _ | j := n
    · omega
    rw [P, Finset.prod_range_succ]
    have pos : 0 < ∏ i ∈ Finset.range j, Nat.nth Nat.Prime i :=
      Finset.prod_pos fun i _ => lt_of_lt_of_le (by decide : 0 < 2) (sizes i).1
    exact (sizes j).1.trans (Nat.le_mul_of_pos_left _ pos)
  have hi : P n ≤ 2 ^ (n ^ 2) := by
    calc
      P n ≤ ∏ _i ∈ Finset.range n, (2 : ℕ) ^ n := by
        apply Finset.prod_le_prod'
        intro i hi
        exact (sizes i).2.trans (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hi))
      _ = _ := by rw [Finset.prod_const, Finset.card_range, ← pow_mul, sq n]
  obtain ⟨p, hp, hr, hb⟩ := H (P n) (n^2) 1 lo hi (by omega) (by simp)
  have eq := Nat.mod_add_div p (P n)
  rw [hr, mul_comm, add_comm] at eq
  have hk : 0 < p / P n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at eq
    have := hp.two_le
    omega
  have mem : p / P n ∈ {k : ℕ | 0 < k ∧ Nat.Prime (k * P n + 1)} :=
    ⟨hk, eq.symm ▸ hp⟩
  refine ⟨sInf {k : ℕ | 0 < k ∧ Nat.Prime (k * P n + 1)}, ⟨Nat.sInf_mem (Set.nonempty_of_mem mem), fun _ h => Nat.sInf_le h⟩, ?_⟩
  apply le_trans (Nat.sInf_le mem)
  rw [← show 2 * 2 = 4 by decide, pow_mul]
  exact (Nat.div_le_div_right hb).trans (by rw [Nat.mul_div_cancel_left _ (by omega : 0 < P n)])
