import OMAStatements.S_opg_special_primes_c2

theorem OMA.solution : type_of% @OMA.S_opg_special_primes_c2.main := by
  intro p hp q hq
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨hp⟩
  have hc : q ≡ 1 [MOD p] ↔ p ∣ q - 1 :=
    Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' hq.one_lt.le)
  rw [hc, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  constructor
  · rintro ⟨hd, he⟩
    let m := (q - 1) / p
    have hm : p * m = q - 1 := Nat.mul_div_cancel' hd
    have hm0 : m ≠ 0 := by
      intro h
      rw [h, mul_zero] at hm
      have := hq.one_lt
      omega
    have h2 : (2 : ZMod q) ≠ 0 := by
      intro h
      change (2 : ZMod q) ^ m = 1 at he
      rw [h, zero_pow hm0] at he
      exact zero_ne_one he
    let u := Units.mk0 (2 : ZMod q) h2
    have hu : u ^ m = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact he
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
    have ho := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [Nat.card_eq_fintype_card, ZMod.card_units, ← hm] at ho
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff u g).mp
      (mem_powers_iff_mem_zpowers.mpr (hg u))
    have hd' : orderOf g ∣ k * m := orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hk, hu])
    rw [ho] at hd'
    obtain ⟨r, hr⟩ := (Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero hm0)).mp hd'
    have hx : (g ^ r) ^ p = u := by rw [← pow_mul, mul_comm, ← hr, hk]
    have hy : (g ^ m) ^ p = 1 := by rw [← pow_mul, mul_comm, ← ho, pow_orderOf_eq_one]
    have hn : g ^ m ≠ 1 := by
      apply pow_ne_one_of_lt_orderOf hm0
      rw [ho]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hm0)
    have root : ∀ x : (ZMod q)ˣ, x ^ p = u → (x : ZMod q) ^ p = 2 := by
      intro x h
      rw [← Units.val_pow_eq_pow_val, h]
      rfl
    refine ⟨↑(g ^ r), ↑(g ^ r * g ^ m), ?_, root _ hx, root _ ?_⟩
    · intro e
      apply hn
      exact mul_left_cancel ((Units.ext e).symm.trans (mul_one (g ^ r)).symm)
    · rw [mul_pow, hx, hy, mul_one]
  · rintro ⟨a, b, hab, ha, hb⟩
    have h2 : (2 : ZMod q) ≠ 0 := by
      intro h
      apply hab
      have hz : ∀ x : ZMod q, x ^ p = 2 → x = 0 := by
        intro x hx
        by_contra hn
        exact pow_ne_zero p hn (hx.trans h)
      exact (hz a ha).trans (hz b hb).symm
    have ha0 : a ≠ 0 := fun h => h2 (ha.symm.trans (by rw [h, zero_pow hp.ne_zero]))
    have hb0 : b ≠ 0 := fun h => h2 (hb.symm.trans (by rw [h, zero_pow hp.ne_zero]))
    have hr : (a / b) ^ p = 1 := by rw [div_pow, ha, hb, div_self h2]
    have ho := orderOf_eq_prime hr (mt (div_eq_one_iff_eq hb0).mp hab)
    have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (div_ne_zero ha0 hb0))
    rw [ho] at hd
    refine ⟨hd, ?_⟩
    rw [← ha, ← pow_mul, Nat.mul_div_cancel' hd]
    exact ZMod.pow_card_sub_one_eq_one ha0
