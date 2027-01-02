import OMAStatements.S_mo_369054_c2

open OMA.S_mo_369054_c2

private theorem search_eq {G : Type} [Monoid G] [Fintype G] [DecidableEq G] (x : G) :
    firstReturn x = orderOf x := by
  unfold firstReturn
  dsimp only
  split
  · rename_i h
    obtain ⟨⟨ha, _⟩, hb⟩ := Finset.mem_filter.mp (Finset.min'_mem _ h) |>.imp_left
      (fun h => Finset.mem_Icc.mp h)
    exact le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(isOfFinOrder_iff_pow_eq_one.mpr ⟨_, ha, hb⟩).orderOf_pos,
        orderOf_le_card_univ⟩, pow_orderOf_eq_one x⟩)) (orderOf_le_of_pow_eq_one ha hb)
  · rename_i h
    by_contra he
    exact h ⟨orderOf x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero (Ne.symm he), orderOf_le_card_univ⟩, pow_orderOf_eq_one x⟩⟩

private theorem kill {n p q : ℕ} [Fact p.Prime] (A : Matrix (Fin n) (Fin n) ℤ)
    (hm : modMatrix n p A = 1) (hp : ¬ p ∣ q) (hq : A ^ q = 1) : A = 1 := by
  let S := ∑ i ∈ Finset.range q, A ^ i
  have hd : S.det ≠ 0 := by
    intro he
    have hz := congrArg (Int.castRingHom (ZMod p)) he
    rw [RingHom.map_det, map_zero] at hz
    change (modMatrix n p S).det = 0 at hz
    have hs : modMatrix n p S = (q : ZMod p) • (1 : Matrix (Fin n) (Fin n) (ZMod p)) := by
      simp [S, map_sum, map_pow, hm, Nat.cast_smul_eq_nsmul]
    rw [hs, Matrix.det_smul, Matrix.det_one, mul_one] at hz
    exact pow_ne_zero _ (show (q : ZMod p) ≠ 0 from
      fun h => hp ((CharP.cast_eq_zero_iff (ZMod p) p q).mp h)) hz
  have hz : S * (A - 1) = 0 := by unfold S; rw [geom_sum_mul, hq, sub_self]
  have ht := congrArg (S.adjugate * ·) hz
  rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul, mul_zero] at ht
  exact sub_eq_zero.mp ((smul_eq_zero.mp ht).resolve_left hd)

private theorem joint {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hf : IsOfFinOrder A)
    (h₂ : modMatrix n 2 A = 1) (h₃ : modMatrix n 3 A = 1) : A = 1 := by
  by_contra ha
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp ha)
  let B := A ^ (orderOf A / q)
  have ho : orderOf B = q := orderOf_pow_orderOf_div hf.orderOf_pos.ne' hd
  have hb : B ^ q = 1 := ho ▸ pow_orderOf_eq_one B
  have he : B = 1 := by
    by_cases h : 2 ∣ q
    · have e := (hq.dvd_iff_eq (by decide : 2 ≠ 1)).mp h
      exact kill (p := 3) B (by simp [B, map_pow, h₃]) (by rw [e]; decide) hb
    · exact kill (p := 2) B (by simp [B, map_pow, h₂]) h hb
  exact hq.ne_one (ho.symm.trans (orderOf_eq_one_iff.mpr he))

private theorem size_mod (n p : ℕ) [NeZero p] :
    Fintype.card (Matrix (Fin n) (Fin n) (ZMod p)) = p ^ (n * n) := by
  rw [← Fintype.card_congr Matrix.of]
  simp [pow_mul]

private theorem positive_mod {n : ℕ} (p : ℕ) {A : Matrix (Fin n) (Fin n) ℤ}
    (h : IsOfFinOrder A) : 0 < orderOf (modMatrix n p A) := by
  apply Nat.pos_of_dvd_of_pos _ h.orderOf_pos
  rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, pow_orderOf_eq_one, map_one]

private theorem exact_period (n r : ℕ) : period n r = orderOf (M n r) := by
  unfold period candidate
  rw [search_eq, search_eq]
  by_cases h : IsOfFinOrder (M n r)
  · have he : M n r ^ Nat.lcm (orderOf (modMatrix n 2 (M n r)))
        (orderOf (modMatrix n 3 (M n r))) = 1 := by
      apply joint _ h.pow
      · rw [map_pow, ← orderOf_dvd_iff_pow_eq_one]
        exact Nat.dvd_lcm_left _ _
      · rw [map_pow, ← orderOf_dvd_iff_pow_eq_one]
        exact Nat.dvd_lcm_right _ _
    rw [if_pos he]
    apply Nat.dvd_antisymm _ (orderOf_dvd_of_pow_eq_one he)
    apply Nat.lcm_dvd <;> rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, pow_orderOf_eq_one, map_one]
  · rw [orderOf_eq_zero_iff.mpr h]
    split
    · rename_i he
      exact Nat.eq_zero_of_not_pos fun hp => h (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hp, he⟩)
    · rfl

private theorem bound_period (n r : ℕ) : period n r ≤ 6 ^ (n * n) := by
  by_cases h : IsOfFinOrder (M n r)
  · unfold period candidate
    rw [search_eq, search_eq]
    split
    · refine (Nat.lcm_le_mul (positive_mod 2 h) (positive_mod 3 h)).trans ?_
      refine (Nat.mul_le_mul orderOf_le_card_univ orderOf_le_card_univ).trans ?_
      rw [size_mod, size_mod, ← mul_pow]; exact le_rfl
    · exact Nat.zero_le _
  · rw [exact_period, orderOf_eq_zero_iff.mpr h]
    exact Nat.zero_le _

theorem OMA.solution : type_of% @OMA.S_mo_369054_c2.main := by
  intro n hn
  obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup (Finset.Icc 3 n)
    ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ (period n)
  change maximumPeriod n = period n s at he
  refine ⟨?_, ⟨s, hs, he.symm⟩, he.symm ▸ bound_period n s⟩
  intro r hr
  refine ⟨?_, ?_, ?_⟩
  · rw [exact_period, orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one]
  · intro q
    rw [exact_period, orderOf_dvd_iff_pow_eq_one]
  · have hc : C n r = C n (min r n) := by
      ext i j
      simp only [C]
      have := j.isLt
      split_ifs <;> first | rfl | omega
    rw [exact_period, M, hc]
    change orderOf (M n (min r n)) ≤ maximumPeriod n
    rw [← exact_period]
    exact Finset.le_sup (f := period n) (Finset.mem_Icc.mpr ⟨le_min hr hn, min_le_right _ _⟩)
