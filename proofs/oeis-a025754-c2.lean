import OMAStatements.S_oeis_a025754_c2

open OMA.S_oeis_a025754_c2 PowerSeries Finset

noncomputable def B : PowerSeries ℚ := PowerSeries.binomialSeries ℚ (1 / 9 : ℚ)
noncomputable def G : PowerSeries ℚ := rescale (-81) B
noncomputable def F0 : PowerSeries ℚ := C (1 / 9 : ℚ) * (C 10 - G)

lemma B_pow : ∀ n : ℕ, B ^ n = PowerSeries.binomialSeries ℚ (n / 9 : ℚ) := by
  intro n
  induction n with
  | zero => simp [B]
  | succ n ih =>
    rw [pow_succ, ih, B, ← PowerSeries.binomialSeries_add]
    congr 1
    push_cast
    ring

lemma G_pow : G ^ 9 = 1 - C 81 * X := by
  rw [G, ← map_pow, B_pow]
  norm_num
  rw [show (1 : ℚ) = ((1 : ℕ) : ℚ) from rfl, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, rescale_X]
  simp [map_neg]
  ring

lemma G_const : constantCoeff G = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, G, coeff_rescale, pow_zero, one_mul, B, PowerSeries.binomialSeries_coeff,
    Ring.choose_zero_right, one_smul]

lemma F0_eq : C 10 - C 9 * F0 = G := by
  simp only [F0, ← mul_assoc, ← map_mul]
  norm_num

lemma F0_pat : IsPatalan9 F0 :=
  ⟨by simp [F0, G_const]; norm_num, by rw [F0_eq, G_pow]⟩

lemma ninth_unique {H K : PowerSeries ℚ} (hH : constantCoeff H = 1) (hK : constantCoeff K = 1)
    (h : H ^ 9 = K ^ 9) : H = K := by
  set S := ∑ i ∈ range 9, H ^ i * K ^ (8 - i)
  have hS : S * (H - K) = 0 := by rw [geom_sum₂_mul, h, sub_self]
  have hne : S ≠ 0 := by
    intro z
    have := congrArg constantCoeff z
    simp [S, map_sum, map_mul, map_pow, hH, hK] at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp hS).resolve_left hne)

lemma unique {F : PowerSeries ℚ} (hF : IsPatalan9 F) : F = F0 := by
  have hc : constantCoeff (C 10 - C 9 * F) = 1 := by simp [hF.1]; norm_num
  have heq : C 10 - C 9 * F = G := ninth_unique hc G_const (hF.2.trans G_pow.symm)
  have hmul : C 9 * F = C 10 - G := by rw [← heq]; ring
  calc
    F = C (1 / 9 : ℚ) * (C 9 * F) := by rw [← mul_assoc, ← map_mul]; norm_num
    _ = F0 := by rw [hmul, F0]

lemma asc_prod (m : ℕ) (x : ℚ) : (ascPochhammer ℚ m).eval x = ∏ i ∈ range m, (x + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, prod_range_succ, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]

lemma asc_neg (m : ℕ) :
    (ascPochhammer ℚ m).eval ((1 / 9 : ℚ) - m) = (-1) ^ m * (ascPochhammer ℚ m).eval (8 / 9 : ℚ) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [asc_prod, asc_prod]
    have hterm : ∀ i ∈ range (m + 1), ((1 / 9 : ℚ) - ↑(m + 1) + i) =
        -((8 / 9 : ℚ) + ↑(m - i)) := by
      intro i hi
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
      push_cast
      rw [Nat.cast_sub hi']
      ring
    rw [prod_congr rfl hterm, prod_neg, card_range]
    congr 1
    rw [← prod_range_reflect (fun i => (8 / 9 : ℚ) + i) (m + 1)]
    refine prod_congr rfl fun x hx => ?_
    have hx' : x ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hx)
    rw [show m + 1 - 1 - x = m - x by omega]


lemma choose_eval (n : ℕ) :
    Ring.choose (1 / 9 : ℚ) n =
      (n.factorial : ℚ)⁻¹ * (ascPochhammer ℚ n).eval ((1 / 9 : ℚ) - n + 1) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]

lemma closed0 (n : ℕ) (hn : 1 ≤ n) :
    coeff n F0 = 81 ^ (n - 1) * (ascPochhammer ℚ (n - 1)).eval (8 / 9 : ℚ) / n.factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  have hG : coeff (m + 1) G = (-81) ^ (m + 1) * Ring.choose (1 / 9 : ℚ) (m + 1) := by
    simp [G, B, coeff_rescale, PowerSeries.binomialSeries_coeff]
  rw [F0, coeff_C_mul, map_sub, coeff_succ_C, zero_sub, hG, choose_eval, Nat.succ_sub_one]
  rw [show (1 / 9 - (m + 1 : ℕ) + 1 : ℚ) = (1 / 9 : ℚ) - m by push_cast; ring]
  rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_natCast, asc_neg]
  have h9 : (1 / 9 : ℚ) - m + m = 1 / 9 := by ring
  rw [h9, show (-81 : ℚ) ^ (m + 1) = (-1) ^ (m + 1) * 81 ^ (m + 1) by
    rw [show (-81 : ℚ) = -1 * 81 by norm_num, mul_pow]]
  field_simp
  ring_nf
  rw [show m * 2 = 2 * m by ring, pow_mul, neg_one_sq, one_pow]
  ring

lemma rec0 (n : ℕ) (hn : 2 ≤ n) :
    (n : ℚ) * coeff n F0 + 9 * (-9 * (n : ℚ) + 10) * coeff (n - 1) F0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h2 : 1 ≤ m + 2 := by omega
  have h1 : 1 ≤ m + 1 := by omega
  rw [show m + 2 - 1 = m + 1 by omega, closed0 (m + 2) h2, closed0 (m + 1) h1]
  simp only [Nat.succ_sub_one]
  have hp : (ascPochhammer ℚ (m + 1)).eval (8 / 9 : ℚ) =
      (ascPochhammer ℚ m).eval (8 / 9 : ℚ) * ((8 / 9 : ℚ) + m) := by
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast]
  rw [hp, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a025754_c2.main := by
  refine ⟨⟨F0, F0_pat, fun F hF => unique hF⟩, fun F hF => ?_⟩
  rw [unique hF]
  exact ⟨fun n hn => rec0 n hn, fun n hn => closed0 n hn⟩
