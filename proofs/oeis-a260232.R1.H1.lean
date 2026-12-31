import OMAReductions.R_oeis_a260232_R1

theorem OMA.solution : OMA.R_oeis_a260232_R1.H1 := by
  have hpc : ∀ k : ℕ, Nat.primeCounting (Nat.nth Nat.Prime k) = k + 1 := fun k => by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k]
    simp [Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k]
  intro r hr
  have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hr
  have ha_pos : 0 < r.num.toNat := by omega
  have hb_pos : 0 < r.den := r.den_pos
  refine ⟨Nat.nth Nat.Prime (r.num.toNat - 1), Nat.nth Nat.Prime (r.den - 1),
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _, ?_⟩
  rw [mul_one, mul_one, hpc, hpc]
  have ha : r.num.toNat - 1 + 1 = r.num.toNat := by omega
  have hb : r.den - 1 + 1 = r.den := by omega
  rw [ha, hb]
  have hnum_cast : ((r.num.toNat : ℕ) : ℚ) = (r.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt hnum_pos)
  rw [hnum_cast, Rat.num_div_den]
