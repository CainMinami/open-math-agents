import OMAStatements.S_oeis_a247031_c2
open PowerSeries OMA.S_oeis_a247031_c2

private theorem diagonal (m : ℕ) : coeff 0 (kernel m ^ 3) = 1 := by
  rw [coeff_zero_eq_constantCoeff, map_pow]
  have h : constantCoeff (kernel m) = 1 := by
    rw [kernel, map_sum, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [zero_pow hk]
    · simp
  rw [h, one_pow]

private theorem uniqueGen (f : ℕ → ℤ) : generates f ↔ f = a := by
  unfold generates transform
  simp only [Finset.sum_range_succ, Nat.sub_self, diagonal, mul_one]
  constructor
  · intro hf
    funext d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      rw [a, eq_sub_iff_add_eq, add_comm, ← hf d]
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      have lt := Finset.mem_range.mp hm
      simp [lt, ih m lt]
  · rintro rfl d
    have ha : a d = (if d = 0 then 1 else 0) -
        ∑ m ∈ Finset.range d, a m * coeff (d - m) (kernel m ^ 3) := by
      rw [a]
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      simp [Finset.mem_range.mp hm]
    rw [ha]
    ring

private theorem cube (F : PowerSeries ℤ) (d : ℕ) :
    ((coeff d (F ^ 3) : ℤ) : ZMod 3) =
      if 3 ∣ d then ((coeff (d / 3) F : ℤ) : ZMod 3) else 0 := by
  let r := Int.castRingHom (ZMod 3)
  let G := PowerSeries.map r F
  have he : PowerSeries.map (frobenius (ZMod 3) 3) (expand 3 (by decide) G) = G ^ 3 :=
    MvPowerSeries.map_frobenius_expand 3 (by decide)
  change r (coeff d (F ^ 3)) = _
  rw [← coeff_map, map_pow, ← he, coeff_map, coeff_expand]
  have hf : frobenius (ZMod 3) 3 = RingHom.id _ := Subsingleton.elim _ _
  simp [hf, G, coeff_map, r]

private theorem sparse (d : ℕ) (hd : ¬ 3 ∣ d) : (a d : ZMod 3) = 0 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hn : d ≠ 0 := by omega
    rw [a, if_neg hn]
    simp only [Int.cast_neg, Int.cast_sum, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro m hm
    have lt := Finset.mem_range.mp hm
    rw [dif_pos lt, Int.cast_mul]
    by_cases h : 3 ∣ m
    · have h' : ¬ 3 ∣ d - m := by omega
      rw [cube, if_neg h', mul_zero]
    · rw [ih m lt h, zero_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a247031_c2.main := by
  refine ⟨uniqueGen, ?_, ?_⟩
  · intro d hd
    exact (ZMod.intCast_eq_intCast_iff _ 0 3).mp (by simpa using sparse d hd)
  · intro B hb n
    have eq := congrFun ((uniqueGen _).mp hb) (3 * n)
    change coeff (3 * n) (B ^ 3) = a (3 * n) at eq
    have hc : (a (3 * n) : ZMod 3) = ((coeff n B : ℤ) : ZMod 3) := by
      rw [← eq, cube, if_pos (dvd_mul_right 3 n), Nat.mul_div_cancel_left _ (by decide)]
    have h : a (3 * n) ≡ coeff n B [ZMOD 3] := (ZMod.intCast_eq_intCast_iff _ _ 3).mp hc
    exact ⟨h.symm.trans, h.trans⟩
