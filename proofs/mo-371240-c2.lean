import OMAStatements.S_mo_371240_c2

private theorem integerSquares (n : ℕ) :
    (∃ x y : ℤ, (n : ℤ) = x ^ 2 + y ^ 2) ↔
    ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n) := by
  rw [← Nat.eq_sq_add_sq_iff]
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨x.natAbs, y.natAbs, ?_⟩
    apply Int.ofNat_inj.mp
    push_cast
    simpa only [Int.natCast_natAbs, sq_abs] using h
  · rintro ⟨x, y, h⟩
    exact ⟨x, y, by exact_mod_cast h⟩

theorem OMA.solution : type_of% @OMA.S_mo_371240_c2.main := by
  intro n
  by_cases hn : n = 0
  · subst n
    exact iff_of_true ⟨⟨0, 0, by norm_num⟩, ⟨0, Nat.totient_zero⟩⟩ (Or.inl rfl)
  rw [or_iff_right hn, integerSquares, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨m, rfl⟩
    have hm := mt Nat.totient_eq_zero.mpr hn
    let D := ∏ p ∈ m.primeFactors, (p - 1)
    have hd : D ∣ m.totient := by
      rw [Nat.totient_eq_div_primeFactors_mul m]
      exact dvd_mul_left _ _
    refine ⟨m.primeFactors, ?_, hd, ?_⟩
    · intro p hp
      exact ⟨Nat.prime_of_mem_primeFactors hp, Nat.mem_divisors.mpr
        ⟨dvd_trans (Finset.dvd_prod_of_mem (fun t : ℕ => t - 1) hp) hd, hn⟩⟩
    · have hD := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
      change (m.totient / D).primeFactors ⊆ _
      rw [Nat.totient_eq_div_primeFactors_mul m, Nat.mul_div_cancel _ hD]
      exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd m)) hm
  · rintro ⟨P, hp, hd, hs⟩
    let D := ∏ p ∈ P, (p - 1)
    let r := n / D
    let R := ∏ p ∈ P, p
    have he : r * D = n := Nat.div_mul_cancel hd
    have hr : r ≠ 0 := fun h => hn (by rw [← he, h, zero_mul])
    have hR : 0 < R := Finset.prod_pos fun p h => (hp p h).1.pos
    have hf : (r * R).primeFactors = P := by
      rw [Nat.primeFactors_mul hr hR.ne', Nat.primeFactors_prod (s := P)
        (fun p h => (hp p h).1), Finset.union_eq_right.mpr hs]
    refine ⟨r * R, ?_⟩
    rw [Nat.totient_eq_div_primeFactors_mul, hf, Nat.mul_div_cancel _ hR]
    exact he
