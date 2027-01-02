import OMAStatements.S_mo_446875_c2

namespace OMA.P_mo_446875_c2

private lemma range_eq_zmultiples {m n : ℕ} (f : ℤ →+ ZMod m × ZMod n) :
    f.range = AddSubgroup.zmultiples (f 1) := by
  ext x
  simp only [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simpa using (map_zsmul f k (1 : ℤ)).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simpa using map_zsmul f k (1 : ℤ)⟩

private lemma card_mul_order {m n : ℕ} [NeZero m] [NeZero n] (f : ℤ →+ ZMod m × ZMod n) :
    Nat.card ((ZMod m × ZMod n) ⧸ f.range) * addOrderOf (f 1) = m * n := by
  have hlag := AddSubgroup.card_mul_index f.range
  rw [AddSubgroup.index_eq_card] at hlag
  have hcard_range : Nat.card f.range = addOrderOf (f 1) := by
    rw [range_eq_zmultiples, Nat.card_zmultiples]
  have hcard_tot : Nat.card (ZMod m × ZMod n) = m * n := by
    simp [Nat.card_prod]
  rw [hcard_range, hcard_tot] at hlag
  linarith

end OMA.P_mo_446875_c2

open OMA.P_mo_446875_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_446875_c2.main := by
  intro m n hm hn
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hmul : ∀ f : ℤ →+ ZMod m × ZMod n,
      Nat.card ((ZMod m × ZMod n) ⧸ f.range) * addOrderOf (f 1) = m * n :=
    card_mul_order
  have hdvd_lcm : ∀ f : ℤ →+ ZMod m × ZMod n, addOrderOf (f 1) ∣ Nat.lcm m n := by
    intro f
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    rcases f 1 with ⟨a, b⟩
    ext
    · change (Nat.lcm m n : ℕ) • a = 0
      rw [nsmul_eq_mul]
      have h0 : ((Nat.lcm m n : ℕ) : ZMod m) = 0 :=
        (ZMod.natCast_eq_zero_iff (Nat.lcm m n) m).mpr (Nat.dvd_lcm_left m n)
      simp [h0]
    · change (Nat.lcm m n : ℕ) • b = 0
      rw [nsmul_eq_mul]
      have h0 : ((Nat.lcm m n : ℕ) : ZMod n) = 0 :=
        (ZMod.natCast_eq_zero_iff (Nat.lcm m n) n).mpr (Nat.dvd_lcm_right m n)
      simp [h0]
  constructor
  · intro f
    have h1 := hmul f
    have h2 := hdvd_lcm f
    refine ⟨h1, h2, ?_⟩
    obtain ⟨k, hk⟩ := h2
    have hgl : Nat.gcd m n * Nat.lcm m n = m * n := Nat.gcd_mul_lcm m n
    have hord_pos : 0 < addOrderOf (f 1) := by
      have hlcm_pos : 0 < Nat.lcm m n := Nat.lcm_pos hm hn
      exact Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hlcm_pos
    have hq : Nat.card ((ZMod m × ZMod n) ⧸ f.range) = Nat.gcd m n * k := by
      have heq : Nat.card ((ZMod m × ZMod n) ⧸ f.range) * addOrderOf (f 1) =
          (Nat.gcd m n * k) * addOrderOf (f 1) := by
        calc Nat.card ((ZMod m × ZMod n) ⧸ f.range) * addOrderOf (f 1)
            = m * n := h1
          _ = Nat.gcd m n * Nat.lcm m n := hgl.symm
          _ = Nat.gcd m n * (addOrderOf (f 1) * k) := by rw [hk]
          _ = (Nat.gcd m n * k) * addOrderOf (f 1) := by ring
      exact Nat.eq_of_mul_eq_mul_right hord_pos heq
    exact ⟨k, hq⟩
  · let f : ℤ →+ ZMod m × ZMod n :=
      AddMonoidHom.prod (Int.castAddHom (ZMod m)) (Int.castAddHom (ZMod n))
    have hf1 : f 1 = ((1 : ZMod m), (1 : ZMod n)) := by simp [f]
    have hord : addOrderOf (f 1) = Nat.lcm m n := by
      apply Nat.dvd_antisymm (hdvd_lcm f)
      apply Nat.lcm_dvd
      · have h0 : addOrderOf (f 1) • (f 1) = 0 := addOrderOf_nsmul_eq_zero (f 1)
        have hfst := congrArg Prod.fst h0
        simp only [hf1, Prod.smul_fst, Prod.fst_zero, nsmul_eq_mul, Prod.fst_mul,
          Prod.fst_natCast, mul_one, ZMod.natCast_eq_zero_iff] at hfst
        rw [hf1]
        exact hfst
      · have h0 : addOrderOf (f 1) • (f 1) = 0 := addOrderOf_nsmul_eq_zero (f 1)
        have hsnd := congrArg Prod.snd h0
        simp only [hf1, Prod.smul_snd, Prod.snd_zero, nsmul_eq_mul, Prod.snd_mul,
          Prod.snd_natCast, mul_one, ZMod.natCast_eq_zero_iff] at hsnd
        rw [hf1]
        exact hsnd
    refine ⟨f, hord, ?_⟩
    have h1 := hmul f
    rw [hord, ← Nat.gcd_mul_lcm m n] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.lcm_pos hm hn) h1
