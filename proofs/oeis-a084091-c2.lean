import OMAStatements.S_oeis_a084091_c2

open OMA.S_oeis_a084091_c2 PowerSeries

private lemma series_eq : G = PowerSeries.mk chi := by
  have e : PowerSeries.mk chi * (1 + X + X ^ 2) = X := by
    rw [mul_add, mul_add, mul_one, pow_two, ← mul_assoc]
    ext n
    match n with
    | 0 => simp [chi]
    | 1 => simp [chi]
    | n+2 =>
      rw [map_add, map_add, coeff_succ_mul_X, coeff_succ_mul_X, coeff_succ_mul_X]
      simp only [coeff_mk, coeff_X, chi]
      split_ifs <;> first | omega | ring_nf
  unfold G
  calc
    _ = (PowerSeries.mk chi * (1 + X + X ^ 2)) * (1 + X + X ^ 2 : PowerSeries ℂ)⁻¹ :=
      congrArg (· * _) e.symm
    _ = _ := by rw [mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]

private def index (p : ℕ × ℕ) := 2 ^ p.1 * p.2

private lemma grouped (s : ℂ) (n : ℕ) :
    (∑' p : index ⁻¹' {n}, ((2 : ℂ) ^ (-s)) ^ p.val.1 *
      LSeries.term chi s p.val.2) = LSeries.term a s n := by
  by_cases hn : n = 0
  · subst n
    rw [LSeries.term, if_pos rfl]
    trans ∑' _ : index ⁻¹' {0}, (0 : ℂ)
    swap
    · simp
    apply tsum_congr
    intro p
    have hp : 2 ^ p.val.1 * p.val.2 = 0 := p.property
    have hz := (mul_eq_zero.mp hp).resolve_left (by positivity)
    simp [hz, LSeries.term]
  let f := fun k : ℕ => coeff n (expand (2 ^ k) (by positivity) G) / (n : ℂ) ^ s
  have support : ∀ k, f k ≠ 0 → 2 ^ k ∣ n := by
    intro k hk
    by_contra h
    simp [f, coeff_expand, h] at hk
  have eq : LSeries.term a s n = ∑' k, f k := by
    rw [LSeries.term, if_neg hn, a, Finset.sum_div]
    symm
    apply tsum_eq_sum
    intro k hk
    by_contra h
    exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.lt_two_pow_self (n := k)).le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (support k h)))))
  let g := fun p : index ⁻¹' {n} => p.val.1
  have inj : Function.Injective g := by
    rintro ⟨⟨k,m⟩, (h : 2^k * m = n)⟩ ⟨⟨l,b⟩, (j : 2^l * b = n)⟩ (e : k = l)
    subst l
    have : m = b := Nat.eq_of_mul_eq_mul_left (by positivity) (h.trans j.symm)
    subst b
    rfl
  have sub : Function.support f ⊆ Set.range g := by
    intro k hk
    obtain ⟨m, hm⟩ := support k hk
    exact ⟨⟨(k,m), hm.symm⟩, rfl⟩
  rw [eq, ← inj.tsum_eq sub]
  apply tsum_congr
  rintro ⟨⟨k,m⟩, (h : 2^k * m = n)⟩
  change ((2 : ℂ) ^ (-s)) ^ k * LSeries.term chi s m =
    coeff n (expand (2 ^ k) (by positivity) G) / (n : ℂ) ^ s
  have hm : m ≠ 0 := by intro e; simp [e] at h; exact hn h.symm
  have cp : ((2 : ℂ) ^ k) ^ s = ((2 : ℂ) ^ s) ^ k := by
    simpa using (Complex.natCast_cpow_natCast_mul 2 k s).symm.trans
      (Complex.cpow_nat_mul (2 : ℕ) k s)
  rw [← h, coeff_expand, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by positivity),
    series_eq, coeff_mk, LSeries.term, if_neg hm, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
    Nat.cast_pow, Nat.cast_ofNat, cp, Complex.cpow_neg, inv_pow, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv_rev]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a084091_c2.main := by
  intro s hs
  have hc : LSeriesSummable chi s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hs
    intro n _
    unfold chi
    split_ifs <;> simp
  refine ⟨hc, ?_⟩
  have hr : ‖(2 : ℂ) ^ (-s)‖ < 1 := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos (show (0 : ℝ) < 2 by norm_num) (-s)
    push_cast at h
    rw [h, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg := hasSum_geometric_of_norm_lt_one hr
  have hl : HasSum (LSeries.term chi s) (LSeries chi s) := hc.LSeriesHasSum
  have hp := hg.mul hl (summable_mul_of_summable_norm hg.summable.norm hl.summable.norm)
  have H := hp.tsum_fiberwise index
  simp only [grouped] at H
  rw [div_eq_mul_inv, mul_comm]
  exact H
