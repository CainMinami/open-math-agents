import OMAStatements.S_mo_171470_c2

open OMA.S_mo_171470_c2

private def shear (m : ℕ) : G where
  val := Matrix.transvection 0 1 (m : ℤ)
  inv := Matrix.transvection 0 1 (-(m : ℤ))
  val_inv := by
    rw [Matrix.transvection_mul_transvection_same (0 : Fin 2) 1 (by decide)]
    simp [Matrix.transvection]
  inv_val := by
    rw [Matrix.transvection_mul_transvection_same (0 : Fin 2) 1 (by decide)]
    simp [Matrix.transvection]

private theorem entry (m : ℕ) : (shear m).val 0 1 = (m : ℤ) := by
  simp [shear, Matrix.transvection]

private theorem memFull (x : G) : x ∈ orbit 1 ⊤ :=
  ⟨x, Subgroup.mem_top _, one_mul x⟩

theorem OMA.solution : type_of% @OMA.S_mo_171470_c2.main := by
  intro k _hk
  dsimp only
  let f : Poly := (MvPolynomial.X (0, 1) ^ 2 + 2) ^ k
  have value (x : G) : (val f x).natAbs = ((x.val 0 1).natAbs ^ 2 + 2) ^ k := by
    simp [f, val, Int.natAbs_pow]
    congr 1
    apply Int.ofNat_inj.mp
    rw [Int.natCast_natAbs, abs_of_nonneg (by positivity)]
    push_cast
    simp [sq_abs]
  refine ⟨?_, f, ?_, ?_⟩
  · have inj : Function.Injective shear := by
      intro a b h
      have e := congrArg (fun x : G => x.val 0 1) h
      simpa only [entry, Int.natCast_inj] using e
    exact (Set.infinite_range_of_injective inj).mono (Set.range_subset_iff.mpr fun m => memFull _)
  · intro q hq
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show q ≠ 0 by omega)
    refine ⟨shear m, memFull _, ?_⟩
    rw [value, entry, Int.natAbs_natCast]
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_two_right]
      exact hm.pow.add_even (even_two : Even (2 : ℕ))
    · rw [add_comm, pow_two, Nat.coprime_add_mul_right_left, Nat.coprime_two_left]
      exact hm
  · have empty : good (orbit 1 ⊤) f k = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
        (show (x.val 0 1).natAbs ^ 2 + 2 ≠ 1 by omega)
      apply hx.2 p hp
      rw [value]
      exact pow_dvd_pow_of_dvd hd k
    rw [empty]
    refine ⟨by simp, rfl, fun h => ?_⟩
    have bad := h 1 (by simp) 1 (memFull _)
    simp [val] at bad
