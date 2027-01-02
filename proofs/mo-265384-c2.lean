import OMAStatements.S_mo_265384_c2

open Filter Topology Complex Real HurwitzZeta
open OMA.S_mo_265384_c2

noncomputable section

private lemma zSeries {s : ℕ} (hs : 1 < s) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + x) ^ s) (Z s x) := by
  have hr : 1 < (s : ℂ).re := by simpa using (show (1 : ℝ) < s by exact_mod_cast hs)
  simpa only [Z, Complex.cpow_natCast] using hasSum_hurwitzZeta_of_one_lt_re hx hr

private lemma bilateral {s : ℕ} (hs : 1 < s) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasSum (fun n : ℤ => 1 / ((x : ℂ) + n) ^ s)
      (Z s x + (-1 : ℂ) ^ s * Z s (1 - x)) := by
  apply HasSum.of_nat_of_neg_add_one
  · simpa only [Int.cast_natCast, add_comm] using zSeries hs (x := x) ⟨hx.le, hx'.le⟩
  · refine ((zSeries hs (x := 1 - x) ⟨by linarith, by linarith⟩).mul_left
      ((-1 : ℂ) ^ s)).congr_fun ?_
    intro n
    push_cast
    rw [show (x : ℂ) + -((n : ℂ) + 1) = -1 * (n + (1 - x : ℂ)) by ring, mul_pow,
      one_div, one_div, mul_inv, ← inv_pow, inv_neg, inv_one]

private def F (z : ℂ) : ℂ := π * Complex.cot (π * z)

/- 沿 x + iy 从上半平面逼近 x。每一项的模由实轴上相应项的模控制。 -/
private lemma realAxis {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    iteratedDeriv k F (x : ℂ) = (-1 : ℂ) ^ k * k.factorial *
      (Z (k + 1) x + (-1 : ℂ) ^ (k + 1) * Z (k + 1) (1 - x)) := by
  have hZ := bilateral (s := k + 1) (by omega) hx hx'
  have hmem : (x : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have he : (n : ℝ) = x := by exact_mod_cast hn
    have h₀ : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have h₁ : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega
  have hF : AnalyticAt ℂ F (x : ℂ) := by
    unfold F Complex.cot
    exact analyticAt_const.mul (AnalyticAt.div (by fun_prop) (by fun_prop)
      (sin_pi_mul_ne_zero hmem))
  have hc : ContinuousAt (iteratedDeriv k F) (x : ℂ) := by
    rw [iteratedDeriv_eq_iterate]
    exact (hF.iterated_deriv k).continuousAt
  let v : ℝ → ℂ := fun y => (x : ℂ) + y * I
  have hv : Tendsto v (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have h : Continuous v := by unfold v; fun_prop
    simpa [v] using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have ht : Tendsto (fun y => ∑' n : ℤ, 1 / (v y + n) ^ (k + 1)) (𝓝[>] 0)
      (𝓝 (∑' n : ℤ, 1 / ((x : ℂ) + n) ^ (k + 1))) := by
    refine tendsto_tsum_of_dominated_convergence hZ.summable.norm ?_ ?_
    · intro n
      exact tendsto_const_nhds.div ((hv.add_const (n : ℂ)).pow _)
        (pow_ne_zero _ (integerComplement_add_ne_zero hmem n))
    · filter_upwards with y n
      simp only [norm_div, norm_one, norm_pow]
      have hpos := norm_pos_iff.mpr (integerComplement_add_ne_zero hmem n)
      have hle : ‖(x : ℂ) + n‖ ≤ ‖v y + n‖ := by
        simpa [v, ← Complex.ofReal_intCast, ← Complex.ofReal_add, Real.norm_eq_abs]
          using Complex.abs_re_le_norm (v y + n)
      gcongr
  rw [hZ.tsum_eq] at ht
  refine tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.comp hv)
    (ht.const_mul ((-1 : ℂ) ^ k * k.factorial)) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : v y ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (v y).im
    simpa [v] using (show 0 < y from hy)
  exact (iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hy').symm.trans
    (iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow hk hy')

private lemma scaleArg (f : ℂ → ℂ) (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun u => f (c * u)) = fun u => c ^ k * iteratedDeriv k f (c * u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext u
    rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, pow_succ, mul_assoc]

private def G (a u : ℂ) : ℂ :=
  Complex.sin (a * u) / (a * Complex.cos (a * u) - Complex.sin (a * u))

private lemma genNeg (a : ℂ) : G (-a) = G a := by
  funext u
  simp only [G, neg_mul, Complex.sin_neg, Complex.cos_neg]
  rw [show -(a * Complex.cos (a * u)) - -Complex.sin (a * u) =
    -(a * Complex.cos (a * u) - Complex.sin (a * u)) by ring, neg_div_neg_eq]

private lemma pEval (k : ℕ) (z : ℝ) (hc : Real.cos z ≠ 0) :
    p k (1 / Real.cos z ^ 2) =
      (1 / (Complex.cos z) ^ 2) * iteratedDeriv k (G (Complex.sin z / Complex.cos z)) 0 := by
  have ht : 1 / Real.cos z ^ 2 - 1 = (Real.sin z / Real.cos z) ^ 2 := by
    field_simp
    linarith [Real.sin_sq_add_cos_sq z]
  have hg : G (↑(Real.sqrt (1 / Real.cos z ^ 2 - 1))) =
      G (Complex.sin z / Complex.cos z) := by
    rw [ht, Real.sqrt_sq_eq_abs]
    rcases le_total 0 (Real.sin z / Real.cos z) with hp | hn
    · rw [abs_of_nonneg hp, ofReal_div, ofReal_sin, ofReal_cos]
    · rw [abs_of_nonpos hn, ofReal_neg, genNeg, ofReal_div, ofReal_sin, ofReal_cos]
  change (↑(1 / Real.cos z ^ 2 : ℝ) : ℂ) *
    iteratedDeriv k (G (↑(Real.sqrt (1 / Real.cos z ^ 2 - 1)))) 0 = _
  rw [hg, ofReal_div, ofReal_one, ofReal_pow, ofReal_cos]

private lemma cotAlg (S C U V : ℂ) (hs : S ≠ 0) (hc : C ≠ 0)
    (hsc : S ^ 2 + C ^ 2 = 1) (hd : S * V - C * U ≠ 0) :
    (C * V + S * U) / (S * V - C * U) =
      C / S + C / S * (1 / C ^ 2 * (U / (S / C * V - U))) := by
  have h : S / C * V - U = (S * V - C * U) / C := by field_simp
  rw [h]
  field_simp
  linear_combination U * (S * V - C * U)⁻¹ * hsc + C * (mul_inv_cancel₀ hd)

/- 余切减角公式在零点附近给出生成函数，缩放参数为 -1 / F(x)。 -/
private lemma cotGen (x : ℂ) (hs : Complex.sin (π * x) ≠ 0)
    (hc : Complex.cos (π * x) ≠ 0) :
    (fun u : ℂ => F (x + (-1 / F x) * u)) =ᶠ[𝓝 0]
      (fun u => F x + F x * (1 / Complex.cos (π * x) ^ 2 *
        G (Complex.sin (π * x) / Complex.cos (π * x)) u)) := by
  let a := Complex.sin (π * x) / Complex.cos (π * x)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hb : (π : ℂ) * (-1 / F x) = -a := by
    unfold a F Complex.cot
    field_simp
  have hd : ∀ᶠ u : ℂ in 𝓝 0, Complex.sin (π * x - a * u) ≠ 0 := by
    exact (show Continuous (fun u : ℂ => Complex.sin (π * x - a * u)) by
      fun_prop).continuousAt.eventually_ne (by simpa using hs)
  filter_upwards [hd] with u hu
  rw [Complex.sin_sub] at hu
  have he : (π : ℂ) * (x + (-1 / F x) * u) = π * x - a * u := by
    rw [mul_add, ← mul_assoc, hb, neg_mul, sub_eq_add_neg]
  unfold F Complex.cot G
  rw [show (π : ℂ) * (x + (-1 / ((π : ℂ) * (Complex.cos (π * x) /
    Complex.sin (π * x)))) * u) = π * x - a * u from he,
    Complex.cos_sub, Complex.sin_sub,
    cotAlg _ _ _ _ hs hc (Complex.sin_sq_add_cos_sq _) hu]
  unfold a
  ring

private lemma reflection (k : ℕ) (x : ℝ) (hk : 1 ≤ k)
    (hx : 0 < x) (hx' : x < 1) (hc : Real.cos (π * x) ≠ 0) :
    rhs k x = Z (k + 1) x + (-1 : ℂ) ^ (k + 1) * Z (k + 1) (1 - x) := by
  have hs : Real.sin (π * x) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hs' : Complex.sin (π * (x : ℂ)) ≠ 0 := by
    simpa only [ofReal_sin, ofReal_mul] using ofReal_ne_zero.mpr hs
  have hc' : Complex.cos (π * (x : ℂ)) ≠ 0 := by
    simpa only [ofReal_cos, ofReal_mul] using ofReal_ne_zero.mpr hc
  have hF : F x ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (div_ne_zero hc' hs')
  have hd := ((cotGen x hs' hc').iteratedDeriv k).eq_of_nhds
  rw [scaleArg (fun z => F ((x : ℂ) + z)) (-1 / F x) k,
    iteratedDeriv_comp_const_add] at hd
  simp only [mul_zero, add_zero] at hd
  rw [iteratedDeriv_const_add hk, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    realAxis hk hx hx'] at hd
  unfold rhs
  rw [pEval k _ hc, ofReal_mul]
  change F x ^ (k + 1) / (k.factorial : ℂ) * _ = _
  rw [pow_succ, div_mul_eq_mul_div, mul_assoc, ← hd]
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hn : (-1 / F x) ^ k * (-1 : ℂ) ^ k = 1 / F x ^ k := by
    rw [← mul_pow, div_mul_eq_mul_div, neg_mul_neg, one_mul, div_pow, one_pow]
  rw [← mul_assoc ((-1 / F x) ^ k), ← mul_assoc ((-1 / F x) ^ k), hn]
  field_simp

private def terms (x : ℝ) (n : ℕ) : ℝ := 1 / ((n : ℝ) + x) ^ 6

private lemma six {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Summable (terms x) ∧ Z 6 x = ↑(∑' n, terms x n) := by
  have h : HasSum (fun n => (↑(terms x n) : ℂ)) (Z 6 x) := by
    simpa only [terms, ofReal_div, ofReal_one, ofReal_pow, ofReal_add, ofReal_natCast]
      using zSeries (s := 6) (by decide) hx
  exact ⟨Complex.summable_ofReal.mp h.summable, by rw [ofReal_tsum, h.tsum_eq]⟩

private lemma tailBound (n : ℕ) : terms (9 / 10) (n + 1) ≤ 1 / ((n : ℝ) + 2) ^ 4 := by
  unfold terms
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ ((9 / 10 : ℝ) ^ 6 * ((n : ℝ) + 2) ^ 2) * ((n : ℝ) + 2) ^ 4 := by
      apply le_mul_of_one_le_left (by positivity)
      nlinarith [show 0 ≤ (n : ℝ) by positivity]
    _ = ((9 / 10 : ℝ) * ((n : ℝ) + 2)) ^ 6 := by ring
    _ ≤ _ := by gcongr; linarith [show 0 ≤ (n : ℝ) by positivity]

private lemma smallZeta : 0 < ∑' n, terms (9 / 10) n ∧ ∑' n, terms (9 / 10) n < 199 / 100 := by
  have hs := (six (x := 9 / 10) (by constructor <;> norm_num)).1
  have h4 := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_four
  have htail : (∑' n : ℕ, terms (9 / 10) (n + 1)) ≤ π ^ 4 / 90 - 1 := by
    have h4' : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 4) (π ^ 4 / 90 - 1) := by
      norm_num [Finset.sum_range_succ] at h4
      simpa only [one_div] using h4
    rw [← h4'.tsum_eq]
    exact ((summable_nat_add_iff 1).mpr hs).tsum_le_tsum tailBound h4'.summable
  rw [hs.tsum_eq_zero_add]
  have hp : 0 ≤ ∑' n : ℕ, terms (9 / 10) (n + 1) := tsum_nonneg fun n => by
    unfold terms
    positivity
  have hπ : π ^ 4 ≤ (3.15 : ℝ) ^ 4 := by gcongr; exact Real.pi_lt_d2.le
  have h0 : terms (9 / 10) 0 = 1000000 / 531441 := by norm_num [terms]
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_265384_c2.main := by
  refine ⟨reflection, ?_⟩
  have hc : Real.cos (π * (1 / 10)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos])).ne'
  have hr := reflection 5 (1 / 10) (by decide) (by norm_num) (by norm_num) hc
  norm_num at hr
  dsimp only
  have he : rhs 5 (1 / 10) - (Z 6 (1 / 10) - Z 6 (9 / 10)) = 2 * Z 6 (9 / 10) := by
    rw [hr]
    ring
  refine ⟨he, ?_⟩
  obtain ⟨hs, ha⟩ := six (x := 1 / 10) (by constructor <;> norm_num)
  have hb := (six (x := 9 / 10) (by constructor <;> norm_num)).2
  have hlarge : 1000000 ≤ ∑' n, terms (1 / 10) n := by
    rw [hs.tsum_eq_zero_add, show terms (1 / 10) 0 = 1000000 by norm_num [terms]]
    exact le_add_of_nonneg_right (tsum_nonneg fun n => by unfold terms; positivity)
  obtain ⟨hpos, hsmall⟩ := smallZeta
  rw [he, ha, hb, norm_mul, ← ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_pos (by linarith)]
  norm_num
  constructor <;> linarith

end
