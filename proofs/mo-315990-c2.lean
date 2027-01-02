import OMAStatements.S_mo_315990_c2

theorem OMA.solution : type_of% @OMA.S_mo_315990_c2.main := by
  suffices h : ∀ n : ℕ, 0 < n → ∃ (M : Ideal GaussianInt) (p : ℕ),
      M.IsMaximal ∧ (⟨2 * (n : ℤ), 1⟩ : GaussianInt) ∈ M ∧
      ringChar (GaussianInt ⧸ M) = p ∧ p.Prime ∧ ¬ p ∣ n ∧ p % 4 = 1 by
    refine ⟨h, fun B => ?_⟩
    obtain ⟨_, p, _, _, _, hp, hd, hm⟩ := h B.factorial (Nat.factorial_pos B)
    exact ⟨p, hp, lt_of_not_ge fun he => hd (Nat.dvd_factorial hp.pos he), hm⟩
  intro n hn
  let z : GaussianInt := ⟨2 * (n : ℤ), 1⟩
  have hz : z.norm = (((2 * n) ^ 2 + 1 : ℕ) : ℤ) := by
    simp [z, Zsqrtd.norm_def, pow_two]
  have hu : z ∈ nonunits GaussianInt := by
    intro u
    have e := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mpr u
    rw [hz] at e
    have : 0 < (2 * n) ^ 2 := by positivity
    omega
  obtain ⟨M, hM, hm⟩ := exists_max_ideal_of_mem_nonunits hu
  let p := ringChar (GaussianInt ⧸ M)
  have hd : p ∣ (2 * n) ^ 2 + 1 := by
    apply ringChar.dvd (R := GaussianInt ⧸ M)
    rw [← map_natCast (Ideal.Quotient.mk M), Ideal.Quotient.eq_zero_iff_mem]
    have e := Zsqrtd.norm_eq_mul_conj z
    rw [hz, Int.cast_natCast] at e
    rw [e]
    exact M.mul_mem_right _ hm
  have hp : p.Prime := by
    apply (CharP.char_is_prime_or_zero (GaussianInt ⧸ M) p).resolve_right
    intro he
    rw [he, zero_dvd_iff] at hd
    omega
  have hnd : ¬ p ∣ 2 * n := fun h =>
    hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow h (by decide : 2 ≠ 0))).mp hd)
  refine ⟨M, p, hM, hm, rfl, hp, fun h => hnd (dvd_mul_of_dvd_right h _), ?_⟩
  have ho := hp.eq_two_or_odd.resolve_left fun he => hnd (he ▸ dvd_mul_right 2 n)
  letI : Fact p.Prime := ⟨hp⟩
  have he := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at he
  have ht := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left he)
  omega
