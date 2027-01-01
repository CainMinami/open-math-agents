import OMAStatements.S_opg_criterion_for_boundedness_of_power_series_c2

open Polynomial Filter Topology
open OMA.S_opg_criterion_for_boundedness_of_power_series_c2

namespace PowerSeriesCriterion

private noncomputable def form : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2

private theorem form_homogeneous : form.IsHomogeneous 2 :=
  (MvPolynomial.isHomogeneous_X_pow _ _).add (MvPolynomial.isHomogeneous_X_pow _ _)

private theorem form_apply (u v : ℝ[X]) :
    MvPolynomial.aeval ![u, v] form = u ^ 2 + v ^ 2 := by
  simp [form]

private theorem represented_nonneg {n : ℕ} {p : ℝ[X]}
    (hp : represents form n p) (x : ℝ) : 0 ≤ p.eval x := by
  obtain ⟨u, v, _, _, rfl⟩ := hp
  rw [form_apply, eval_add, eval_pow, eval_pow]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/- 从一个非实根提取严格正的实二次因子，同时把次数预算减少一。 -/
private theorem split_factor (p : ℝ[X]) (hp : ∀ x : ℝ, 0 < p.eval x)
    (hd : p.natDegree ≠ 0) :
    ∃ a b : ℝ, ∃ q : ℝ[X],
      p = ((X - C a) ^ 2 + C b ^ 2) * q ∧
      (∀ x : ℝ, 0 < q.eval x) ∧ p.natDegree = 2 + q.natDegree := by
  have hdeg : p.degree ≠ 0 := by
    intro h
    apply hd
    simp [natDegree, h]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p hdeg
  have hi : z.im ≠ 0 := by
    intro h
    have he : (z.re : ℂ) = z := Complex.ext rfl (by simp [h])
    have he' : aeval (z.re : ℂ) p = 0 := he.symm ▸ hz
    have hcast : aeval (z.re : ℂ) p = (↑(p.eval z.re) : ℂ) :=
      aeval_ofReal (K := ℂ) p z.re
    rw [hcast] at he'
    exact (hp z.re).ne' (Complex.ofReal_eq_zero.mp he')
  let d : ℝ[X] := (X - C z.re) ^ 2 + C z.im ^ 2
  have heq : X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) = d := by
    have hnorm : ‖z‖ ^ 2 = z.im ^ 2 + z.re ^ 2 := by
      linarith [Complex.sq_norm_sub_sq_re z]
    rw [hnorm, map_mul, map_ofNat, map_add, map_pow, map_pow]
    unfold d
    ring
  have hdvd := p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz hi
  rw [heq] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hdpos (x : ℝ) : 0 < d.eval x := by
    simp only [d, eval_add, eval_pow, eval_sub, eval_X, eval_C]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)
  have hqpos (x : ℝ) : 0 < q.eval x := by
    have h := hp x
    rw [hq, eval_mul] at h
    exact pos_of_mul_pos_right h (hdpos x).le
  have hdd : d.natDegree = 2 := by
    rw [← heq, sub_eq_add_neg, ← neg_mul, ← map_neg]
    simpa only [map_one, one_mul] using (natDegree_quadratic (a := (1 : ℝ)) (b := -(2 * z.re))
      (c := ‖z‖ ^ 2) one_ne_zero)
  have hd0 : d ≠ 0 := by intro h; simp [h] at hdd
  have hq0 : q ≠ 0 := by
    intro h
    have := hqpos 0
    simp [h] at this
  exact ⟨z.re, z.im, q, hq, hqpos, by rw [hq, natDegree_mul hd0 hq0, hdd]⟩

/- 用二平方恒等式合并所有共轭根对。 -/
private theorem positive_rep (n : ℕ) (p : ℝ[X]) (hp : ∀ x : ℝ, 0 < p.eval x)
    (hd : p.natDegree ≤ 2 * n) : represents form n p := by
  induction n generalizing p with
  | zero =>
    have he := eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
    have hc := hp 0
    rw [he, eval_C] at hc
    refine ⟨C (Real.sqrt (p.coeff 0)), 0, by simp, by simp, ?_⟩
    rw [form_apply, ← map_pow, Real.sq_sqrt hc.le, zero_pow (by decide), add_zero]
    exact he.symm
  | succ n ih =>
    by_cases h : p.natDegree = 0
    · obtain ⟨u, v, hu, hv, e⟩ := ih p hp (by omega)
      exact ⟨u, v, hu.trans (Nat.le_succ _), hv.trans (Nat.le_succ _), e⟩
    obtain ⟨a, b, q, he, hq, hdq⟩ := split_factor p hp h
    obtain ⟨u, v, hu, hv, e⟩ := ih q hq (by omega)
    rw [form_apply] at e
    have hlin (w : ℝ[X]) (hw : w.natDegree ≤ n) :
        ((X - C a) * w).natDegree ≤ n + 1 :=
      natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)
    have hconst (w : ℝ[X]) (hw : w.natDegree ≤ n) :
        (C b * w).natDegree ≤ n + 1 :=
      natDegree_mul_le.trans (by rw [natDegree_C]; omega)
    refine ⟨(X - C a) * u - C b * v, (X - C a) * v + C b * u,
      (natDegree_sub_le _ _).trans (max_le (hlin u hu) (hconst v hv)),
      natDegree_add_le_of_degree_le (hlin v hv) (hconst u hu), ?_⟩
    rw [form_apply, he, ← e]
    ring

private theorem section_eval (a : ℕ → ℝ) (R n : ℕ) (x : ℝ) :
    (sectionPoly a R n).eval x =
      ∑ k ∈ Finset.range (2 * n), a k * ((R : ℝ) * x) ^ k := by
  simp only [sectionPoly, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, mul_pow,
    mul_assoc]

private theorem section_degree (a : ℕ → ℝ) (R n : ℕ) :
    (sectionPoly a R n).natDegree ≤ 2 * n := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply natDegree_mul_le.trans
  rw [natDegree_C, natDegree_X_pow, zero_add]
  exact (Finset.mem_range.mp hk).le

private theorem double_tendsto : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
  tendsto_atTop_mono (f := fun n => n) (by intro n; omega) tendsto_id

/- 在 |x| ≤ 2 上用同一绝对收敛级数控制所有尾项。 -/
private theorem inside (a : ℕ → ℝ) (ha : ∀ y : ℝ, Summable (fun k => a k * y ^ k))
    (M : ℝ) (hM : ∀ y : ℝ, |∑' k, a k * y ^ k| ≤ M) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ 2 → |(sectionPoly a R n).eval x| < M + 1 := by
  let g := fun k : ℕ => |a k * ((R : ℝ) * 2) ^ k|
  have hg : Summable g := (ha _).abs
  have ht := (tendsto_sum_nat_add g).comp double_tendsto
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  intro x hx
  let f := fun k : ℕ => a k * ((R : ℝ) * x) ^ k
  have hf : Summable f := ha _
  have hmaj (k : ℕ) : ‖f k‖ ≤ g k := by
    simp only [f, g, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) k)
      (abs_nonneg _)
  have ht' := ((summable_nat_add_iff (2 * n)).mpr hf).hasSum.norm_le_of_bounded
    ((summable_nat_add_iff (2 * n)).mpr hg).hasSum (fun k => hmaj (k + 2 * n))
  rw [Real.norm_eq_abs] at ht'
  rw [section_eval]
  change |∑ k ∈ Finset.range (2 * n), f k| < M + 1
  rw [eq_sub_of_add_eq (hf.sum_add_tsum_nat_add (2 * n))]
  exact (abs_sub _ _).trans_lt (add_lt_add_of_le_of_lt (hM _) (ht'.trans_lt hn))

/- 在 |x| ≥ 2 上，每一项相对于半径 2 的放大率至多为 (|x|/2)^(2n)。
半径 2 的绝对和固定，因此最终小于 2^(2n)。 -/
private theorem outside (a : ℕ → ℝ) (ha : ∀ y : ℝ, Summable (fun k => a k * y ^ k))
    (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 2 ≤ |x| → |(sectionPoly a R n).eval x| ≤ x ^ (2 * n) := by
  let g := fun k : ℕ => |a k * ((R : ℝ) * 2) ^ k|
  have hg : Summable g := (ha _).abs
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp
    double_tendsto
  filter_upwards [ht.eventually (eventually_ge_atTop (∑' k, g k))] with n hn
  intro x hx
  let t := |x| / 2
  have ht1 : 1 ≤ t := by dsimp [t]; linarith
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have he : |(R : ℝ) * x| = |(R : ℝ) * 2| * t := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    unfold t
    ring
  rw [section_eval]
  calc
    _ ≤ ∑ k ∈ Finset.range (2 * n), |a k * ((R : ℝ) * x) ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (2 * n), g k * t ^ (2 * n) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [abs_mul, abs_pow, he, mul_pow, ← mul_assoc]
        simp only [g, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ ht1 (Finset.mem_range.mp hk).le) (by positivity)
    _ = (∑ k ∈ Finset.range (2 * n), g k) * t ^ (2 * n) := (Finset.sum_mul ..).symm
    _ ≤ (2 : ℝ) ^ (2 * n) * t ^ (2 * n) :=
        mul_le_mul_of_nonneg_right
          ((hg.sum_le_tsum _ (fun k _ => abs_nonneg _)).trans hn) (pow_nonneg ht0 _)
    _ = x ^ (2 * n) := by
        rw [← mul_pow, show 2 * t = |x| by unfold t; ring, pow_abs_two_mul]

private theorem certificates (a : ℕ → ℝ) (ha : ∀ y : ℝ, Summable (fun k => a k * y ^ k))
    (M : ℝ) (hM : ∀ y : ℝ, |∑' k, a k * y ^ k| ≤ M) :
    ∃ B : ℕ, ∀ R : ℕ, ∀ᶠ n : ℕ in atTop,
      represents form n (X ^ (2 * n) + C (B : ℝ) + sectionPoly a R n) ∧
      represents form n (X ^ (2 * n) + C (B : ℝ) - sectionPoly a R n) := by
  obtain ⟨B, hB⟩ := exists_nat_gt (M + 1)
  have hB0 : 0 < (B : ℝ) := by linarith [(abs_nonneg _).trans (hM 0)]
  refine ⟨B, fun R => ?_⟩
  filter_upwards [inside a ha M hM R, outside a ha R] with n hsmall hlarge
  have hbound (x : ℝ) : |(sectionPoly a R n).eval x| < x ^ (2 * n) + (B : ℝ) := by
    rcases le_total |x| 2 with hx | hx
    · have hn : 0 ≤ x ^ (2 * n) := by rw [← pow_abs_two_mul]; positivity
      exact ((hsmall x hx).trans hB).trans_le (le_add_of_nonneg_left hn)
    · exact (hlarge x hx).trans_lt (lt_add_of_pos_right _ hB0)
  have hd : (X ^ (2 * n) + C (B : ℝ)).natDegree ≤ 2 * n := natDegree_X_pow_add_C.le
  constructor
  · apply positive_rep n _ _ (natDegree_add_le_of_degree_le hd (section_degree a R n))
    intro x
    simp only [eval_add, eval_pow, eval_X, eval_C]
    linarith [(abs_lt.mp (hbound x)).1]
  · apply positive_rep n _ _ ((natDegree_sub_le _ _).trans (max_le hd (section_degree a R n)))
    intro x
    simp only [eval_sub, eval_add, eval_pow, eval_X, eval_C]
    exact sub_pos.mpr (abs_lt.mp (hbound x)).2

/- 固定任意实数 x，取 R > |x|。代入 x/R 后，补项趋于零，
两个表示分别控制原部分和的下界和上界。 -/
private theorem bound_of_certificates (a : ℕ → ℝ)
    (ha : ∀ y : ℝ, Summable (fun k => a k * y ^ k)) (B : ℕ)
    (hB : ∀ R : ℕ, ∀ᶠ n : ℕ in atTop,
      represents form n (X ^ (2 * n) + C (B : ℝ) + sectionPoly a R n) ∧
      represents form n (X ^ (2 * n) + C (B : ℝ) - sectionPoly a R n)) (x : ℝ) :
    |∑' k, a k * x ^ k| ≤ (B : ℝ) := by
  obtain ⟨R, hR⟩ := exists_nat_gt |x|
  have hR0 := (abs_nonneg x).trans_lt hR
  let t := x / (R : ℝ)
  have ht : |t| < 1 := by
    rw [show t = x / R from rfl, abs_div, abs_of_pos hR0, div_lt_one hR0]
    exact hR
  have htx : (R : ℝ) * t = x := mul_div_cancel₀ _ hR0.ne'
  have hsum : Tendsto (fun n => |(sectionPoly a R n).eval t|) atTop
      (𝓝 |∑' k, a k * x ^ k|) := by
    simp only [section_eval, htx]
    exact ((ha x).hasSum.tendsto_sum_nat.comp double_tendsto).abs
  have htop : Tendsto (fun n : ℕ => t ^ (2 * n) + (B : ℝ)) atTop (𝓝 (B : ℝ)) := by
    simpa only [Function.comp_def, zero_add] using
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one ht).comp double_tendsto).add_const (B : ℝ)
  apply le_of_tendsto_of_tendsto hsum htop
  filter_upwards [hB R] with n hn
  have hl := represented_nonneg hn.1 t
  have hu := represented_nonneg hn.2 t
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_C] at hl hu
  exact abs_le.mpr ⟨by linarith, sub_nonneg.mp hu⟩

end PowerSeriesCriterion

open PowerSeriesCriterion

theorem OMA.solution : type_of% @OMA.S_opg_criterion_for_boundedness_of_power_series_c2.main := by
  refine ⟨form, form_homogeneous, ?_⟩
  intro a ha
  constructor
  · rintro ⟨M, hM⟩
    exact certificates a ha M hM
  · rintro ⟨B, hB⟩
    exact ⟨B, bound_of_certificates a ha B hB⟩
