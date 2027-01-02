import OMAStatements.S_mo_364413_c2

theorem OMA.solution : type_of% @OMA.S_mo_364413_c2.main := by
  intro q r _ hr hqr _
  let S := (Finset.range (q + 1)).filter Nat.Prime
  let f := fun p : ℕ => orderOf (r : ZMod p)
  have prime (p : ℕ) (hp : p ∈ S) : p.Prime := (Finset.mem_filter.mp hp).2
  have local_iff (p k : ℕ) : f p ∣ k ↔ r ^ k ≡ 1 [MOD p] := by
    unfold f
    rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]
  change IsLeast _ (S.lcm f)
  constructor
  · constructor
    · apply Nat.pos_of_ne_zero
      apply Finset.lcm_ne_zero_iff.mpr
      intro p hp
      have hle := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      have hc := (Nat.coprime_primes hr (prime p hp)).mpr (by omega : r ≠ p)
      let _ : NeZero p := ⟨(prime p hp).ne_zero⟩
      let u := ZMod.unitOfCoprime r hc
      change orderOf (u : ZMod p) ≠ 0
      rw [orderOf_units]
      exact (orderOf_pos u).ne'
    · rw [Nat.modEq_iff_dvd, primorial, Nat.cast_prod]
      apply Finset.prod_dvd_of_coprime
      · intro p hp t ht hne
        have hc := (Nat.coprime_primes (prime p hp) (prime t ht)).mpr hne
        refine ⟨Nat.gcdA p t, Nat.gcdB p t, ?_⟩
        change Nat.gcdA p t * (p : ℤ) + Nat.gcdB p t * (t : ℤ) = 1
        simpa only [hc.gcd_eq_one, Nat.cast_one, mul_comm] using (Nat.gcd_eq_gcd_ab p t).symm
      · intro p hp
        exact Nat.modEq_iff_dvd.mp ((local_iff p _).mp (Finset.dvd_lcm hp))
  · intro k hk
    apply Nat.le_of_dvd hk.1
    apply Finset.lcm_dvd_iff.mpr
    intro p hp
    apply (local_iff p k).mpr
    exact Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem (fun i : ℕ => i) hp) hk.2
