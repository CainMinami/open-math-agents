import OMAReductions.R_oeis_a262707_R1

-- Credit: @charlesbreeze
-- Credit: @thatoneguy006 for the reduction, @gblacher2 for the statement.
-- Source: https://oeis.org/A262707 (Zhi-Wei Sun)

-- The square at the upper floor cannot equal the upper prime.
theorem OMA.solution : OMA.R_oeis_a262707_R1.H1 := by
  intro j hj gap
  rw [Real.floor_real_sqrt_eq_nat_sqrt, Real.floor_real_sqrt_eq_nat_sqrt,
    Int.ofNat_lt] at gap
  let m := Nat.sqrt (Nat.nth Nat.Prime (j^2))
  have lo : Nat.nth Nat.Prime (j^2 - 1) < m^2 := Nat.sqrt_lt'.mp gap
  have hi : m^2 < Nat.nth Nat.Prime (j^2) := by
    refine lt_of_le_of_ne (Nat.sqrt_le' _) ?_
    intro he
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (he.symm ▸ Nat.prime_nth_prime (j^2) : (m^2).Prime)
  refine ⟨m, ?_, le_antisymm ?_ ?_⟩
  · have h := Nat.add_two_le_nth_prime (j^2-1)
    by_contra! hlt
    have := Nat.pow_le_pow_left hlt.le 2
    omega
  · exact (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mpr hi
  · have h : j^2 - 1 < Nat.primeCounting (m^2) :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_of_lt lo)
    omega
