import OMAStatements.S_mo_417212_c2

theorem OMA.solution : type_of% @OMA.S_mo_417212_c2.main := by
  intro m n cop hm hn
  have hf := frobeniusNumber_pair cop hm hn
  refine ⟨hf, ?_⟩
  have h := (frobeniusNumber_iff.mp hf).2 (1 + m * n) (by omega)
  rw [AddSubmonoid.mem_closure_pair] at h
  simp only [smul_eq_mul] at h
  obtain ⟨a, b, hab⟩ := h
  have ha : a * m ≡ 1 [MOD n] := by
    simpa [Nat.ModEq] using congrArg (fun t => t % n) hab
  let u := a % n
  have hu : u * m ≡ 1 [MOD n] :=
    ((show u ≡ a [MOD n] from Nat.mod_mod a n).mul_right m).trans ha
  refine ⟨u, Nat.mod_lt _ (by omega), hu, ?_⟩
  ext x
  simp only [Set.mem_setOf_eq, AddSubmonoid.mem_closure_pair, smul_eq_mul]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨i, j, rfl⟩
    have he : u * (i * m + j * n) ≡ i [MOD n] := by
      rw [mul_add, show u * (i * m) = u * m * i by ring, ← mul_assoc u j n]
      simpa [Nat.ModEq] using hu.mul_right i
    rw [show u * (i * m + j * n) % n = i % n from he]
    exact le_trans (Nat.mul_le_mul_right m (Nat.mod_le i n)) (Nat.le_add_right _ _)
  · intro hx
    have he : (u * x % n) * m ≡ x [MOD n] := by
      refine ((show u * x % n ≡ u * x [MOD n] from Nat.mod_mod _ _).mul_right m).trans ?_
      rw [mul_right_comm]
      simpa using hu.mul_right x
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add hx).mp he
    exact ⟨_, j, by rw [mul_comm j n]; exact hj.symm⟩
