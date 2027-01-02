import OMAStatements.S_mo_378402_c2

open ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_mo_378402_c2.main := by
  intro q k n hp _ _ hcop _ hperf A B D u v
  have hprod : A * B = 2 * (q ^ k * n ^ 2) := by
    rw [← hperf, isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left k).pow_right 2)]
  have hgeom : A * (q - 1) + 1 = q ^ k * q := by
    have h := geom_sum_mul_add (q - 1) (k + 1)
    rw [Nat.sub_add_cancel hp.one_le, pow_succ] at h
    unfold A
    rw [sigma_one_apply_prime_pow hp]
    exact h
  have hdiv : q ^ k ∣ B := by
    have h : q ^ k ∣ A * (q - 1) * B + B := by
      rw [← add_one_mul, hgeom, mul_assoc]
      exact dvd_mul_right _ _
    have ht : q ^ k ∣ A * (q - 1) * B := by
      rw [mul_right_comm, hprod]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
    exact (Nat.dvd_add_iff_right ht).mpr h
  have hB : q ^ k * D = B := Nat.mul_div_cancel' hdiv
  have hlift : A * ((q - 1) * D) + D = q * B := by
    rw [← mul_assoc, ← add_one_mul, hgeom, mul_comm (q ^ k) q, mul_assoc, hB]
  have hg : Nat.gcd A B = Nat.gcd A D := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B)
        ((q - 1) * D))).mpr
      rw [hlift]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      exact hB ▸ (dvd_mul_of_dvd_right (Nat.gcd_dvd_right A D) (q ^ k))
  have hi := congrArg (fun t : ℕ => (t : ℤ)) hlift
  push_cast [Nat.cast_sub hp.one_le] at hi
  rw [hg, Nat.gcd_eq_gcd_ab]
  unfold u v
  linear_combination (Nat.gcdB A D) * hi
