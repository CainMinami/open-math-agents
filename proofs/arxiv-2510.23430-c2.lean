import OMAStatements.S_arxiv_2510_23430_c2

open Filter Topology MeasureTheory
open scoped Real

namespace OMA_P_2510_23430_c2

open OMA.S_arxiv_2510_23430_c2

/-! ### Part 1: Single-factor Taylor expansion (parent display verbatim) -/

private lemma part1 (p x y : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hx0 : -1 ≤ x) (hx1 : x ≤ p / (1 - p)) (hy0 : 0 ≤ y) (hxy : x ≤ y) :
    (∀ z : ℂ, ‖z‖ ≤ 1 →
      HasSum (fun m : ℕ => (coeff x y m : ℂ) * z ^ (m + 1))
        ((1 - (x : ℂ) * (z - 1)) / (1 - (y : ℂ) * (z - 1)) - (1 + (x : ℂ)) / (1 + (y : ℂ)))) ∧
    (∀ m : ℕ, 0 ≤ coeff x y m) := by
  have hy1 : 0 < 1 + y := by linarith
  refine ⟨fun z hz => ?_, fun m => ?_⟩
  · let q : ℂ := ((y : ℂ) / (1 + (y : ℂ))) * z
    have hq_norm : ‖q‖ < 1 := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hy0,
        show (1 + (y : ℂ)) = ((1 + y : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hy1.le]
      calc y / (1 + y) * ‖z‖ ≤ y / (1 + y) * 1 :=
            mul_le_mul_of_nonneg_left hz (div_nonneg hy0 hy1.le)
        _ = y / (1 + y) := mul_one _
        _ < 1 := (div_lt_one hy1).mpr (by linarith)
    have hgeom : HasSum (fun m : ℕ => q ^ m) (1 - q)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hq_norm
    let c : ℂ := (((y - x) / (1 + y) ^ 2 : ℝ) : ℂ) * z
    have hmul := hgeom.mul_left c
    have hterm : (fun m : ℕ => c * q ^ m) = (fun m : ℕ => (coeff x y m : ℂ) * z ^ (m + 1)) := by
      funext m
      dsimp only [c, q, coeff]
      rw [mul_pow, div_pow]
      push_cast
      have h1y_c : (1 + (y : ℂ)) ≠ 0 := by exact_mod_cast hy1.ne'
      rw [pow_succ z m]
      field_simp [h1y_c]
      ring
    rw [hterm] at hmul
    have hden1 : (1 + (y : ℂ)) ≠ 0 := by exact_mod_cast hy1.ne'
    have hden2 : 1 - (y : ℂ) * (z - 1) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
      have hzre : z.re ≤ 1 := le_trans (Complex.re_le_norm z) hz
      nlinarith
    have hden4 : (1 + (y : ℂ)) - (y : ℂ) * z ≠ 0 := by
      intro h0
      exact hden2 (by
        have h : (1 : ℂ) - (y : ℂ) * (z - 1) = (1 + (y : ℂ)) - (y : ℂ) * z := by ring
        rw [h]; exact h0)
    have hsum_eq : c * (1 - q)⁻¹ =
        (1 - (x : ℂ) * (z - 1)) / (1 - (y : ℂ) * (z - 1)) - (1 + (x : ℂ)) / (1 + (y : ℂ)) := by
      dsimp only [c, q]
      have hsub : 1 - (y : ℂ) / (1 + (y : ℂ)) * z = ((1 + (y : ℂ)) - (y : ℂ) * z) / (1 + (y : ℂ)) := by
        field_simp [hden1]
      rw [hsub]
      push_cast
      field_simp [hden1, hden2, hden4]
      ring
    rwa [hsum_eq] at hmul
  · dsimp only [coeff]
    exact div_nonneg (mul_nonneg (by linarith) (pow_nonneg hy0 m)) (pow_nonneg hy1.le _)

/-! ### Part 2: Proposition `topologicalprop` -/

private lemma basicFactor_re_pos (p : ℝ) {f : ℂ → ℂ} (hf : IsBasicFactor p f) :
    ∃ x y : ℝ, -1 ≤ x ∧ x ≤ p / (1 - p) ∧ 0 ≤ y ∧ x ≤ y ∧
      (∀ z : ℂ, f z = (1 - (x : ℂ) * (z - 1)) / (1 - (y : ℂ) * (z - 1))) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 - (y : ℂ) * (z - 1) ≠ 0) := by
  obtain ⟨x, y, hx0, hx1, hy0, hxy, heq⟩ := hf
  refine ⟨x, y, hx0, hx1, hy0, hxy, heq, fun z hz h0 => ?_⟩
  have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hre := congrArg Complex.re h0
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
  have hzre : z.re ≤ 1 := le_trans (Complex.re_le_norm z) hzn
  nlinarith

private lemma basicFactor_props (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) {f : ℂ → ℂ}
    (hf : IsBasicFactor p f) :
    DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    ContinuousOn f (Metric.closedBall 0 1) ∧
    ∃ a : ℕ → ℝ, (∀ m, 0 ≤ a m) ∧ Summable a ∧ (∑' m, a m = 1) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, HasSum (fun m : ℕ => (a m : ℂ) * z ^ m) (f z) := by
  obtain ⟨x, y, hx0, hx1, hy0, hxy, heq, hne⟩ := basicFactor_re_pos p hf
  have hdiff_on : DifferentiableOn ℂ f (Metric.closedBall 0 1) := by
    intro z hz
    have hnum : DifferentiableAt ℂ (fun w : ℂ => 1 - (x : ℂ) * (w - 1)) z := by fun_prop
    have hden : DifferentiableAt ℂ (fun w : ℂ => 1 - (y : ℂ) * (w - 1)) z := by fun_prop
    have hq : DifferentiableAt ℂ (fun w => (1 - (x : ℂ) * (w - 1)) / (1 - (y : ℂ) * (w - 1))) z :=
      hnum.div hden (hne z hz)
    have hfeq : f = fun w => (1 - (x : ℂ) * (w - 1)) / (1 - (y : ℂ) * (w - 1)) := funext heq
    rw [hfeq]; exact hq.differentiableWithinAt
  have hcont : ContinuousOn f (Metric.closedBall 0 1) := hdiff_on.continuousOn
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 1) := hdiff_on.mono Metric.ball_subset_closedBall
  let a : ℕ → ℝ := fun m => match m with
    | 0 => (1 + x) / (1 + y)
    | m + 1 => coeff x y m
  have hp1_pair := part1 p x y hp0 hp1 hx0 hx1 hy0 hxy
  have ha_nn : ∀ m, 0 ≤ a m := fun m => match m with
    | 0 => div_nonneg (by linarith) (by linarith)
    | m + 1 => hp1_pair.2 m
  have hhs : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, HasSum (fun m : ℕ => (a m : ℂ) * z ^ m) (f z) := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [heq z]
    have htail := hp1_pair.1 z hzn
    have hshift : HasSum (fun m : ℕ => (a (m + 1) : ℂ) * z ^ (m + 1))
        ((1 - (x : ℂ) * (z - 1)) / (1 - (y : ℂ) * (z - 1)) - (a 0 : ℂ) * z ^ 0) := by
      simpa [a] using htail
    exact (hasSum_nat_add_iff' 1).mp (by simpa [Finset.sum_range_one] using hshift)
  have hhs1 := hhs 1 (by simp [Metric.mem_closedBall])
  have hf1 : f 1 = 1 := by rw [heq 1]; simp
  rw [hf1] at hhs1
  have hhs1_re : HasSum a 1 := by
    have h := Complex.hasSum_re hhs1
    simpa using h
  exact ⟨hdiff, hcont, a, ha_nn, hhs1_re.summable, hhs1_re.tsum_eq, hhs⟩

private lemma summable_prod_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) (hg_nn : ∀ b, 0 ≤ g b)
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  classical
  refine summable_of_sum_le (c := (∑' a, f a) * (∑' b, g b))
    (fun p => mul_nonneg (hf_nn p.1) (hg_nn p.2)) fun s => ?_
  calc ∑ p ∈ s, f p.1 * g p.2
      ≤ ∑ p ∈ (s.image Prod.fst) ×ˢ (s.image Prod.snd), f p.1 * g p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩)
          (fun p _ _ => mul_nonneg (hf_nn p.1) (hg_nn p.2))
    _ = (∑ a ∈ s.image Prod.fst, f a) * (∑ b ∈ s.image Prod.snd, g b) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (∑' a, f a) * (∑' b, g b) :=
        mul_le_mul (hf.sum_le_tsum _ fun a _ => hf_nn a) (hg.sum_le_tsum _ fun b _ => hg_nn b)
          (Finset.sum_nonneg fun b _ => hg_nn b) (tsum_nonneg hf_nn)

private lemma cauchyProd_props {a b : ℕ → ℝ} {f g : ℂ → ℂ}
    (ha_nn : ∀ m, 0 ≤ a m) (hb_nn : ∀ m, 0 ≤ b m)
    (ha_sum : Summable a) (hb_sum : Summable b)
    (ha_one : ∑' m, a m = 1) (hb_one : ∑' m, b m = 1)
    (hf : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, HasSum (fun m : ℕ => (a m : ℂ) * z ^ m) (f z))
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, HasSum (fun m : ℕ => (b m : ℂ) * z ^ m) (g z)) :
    ∃ c : ℕ → ℝ, (∀ m, 0 ≤ c m) ∧ Summable c ∧ (∑' m, c m = 1) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        HasSum (fun m : ℕ => (c m : ℂ) * z ^ m) (f z * g z) := by
  let c : ℕ → ℝ := fun m => ∑ j ∈ Finset.range (m + 1), a j * b (m - j)
  have hc_nn : ∀ m, 0 ≤ c m := fun m =>
    Finset.sum_nonneg fun j _ => mul_nonneg (ha_nn j) (hb_nn (m - j))
  have hprod_r : Summable (fun p : ℕ × ℕ => a p.1 * b p.2) :=
    summable_prod_of_nonneg ha_nn hb_nn ha_sum hb_sum
  have htsum_eq : (∑' m, a m) * (∑' m, b m) = ∑' m, c m :=
    ha_sum.tsum_mul_tsum_eq_tsum_sum_range hb_sum hprod_r
  have hc_sum : Summable c := by
    have h1 := (Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 + p.2)).summable_iff.mpr hprod_r
    have h2 : Summable (fun m : ℕ => ∑' p : { q : ℕ × ℕ // q.1 + q.2 = m }, a p.val.1 * b p.val.2) :=
      h1.sigma
    refine h2.congr fun m => ?_
    have hbij : (∑' p : { q : ℕ × ℕ // q.1 + q.2 = m }, a p.val.1 * b p.val.2) =
        ∑ j ∈ Finset.range (m + 1), a j * b (m - j) := by
      let S : Finset (ℕ × ℕ) := (Finset.range (m + 1)).image (fun j => (j, m - j))
      have hmem : ∀ q : ℕ × ℕ, q ∈ S ↔ q.1 + q.2 = m := fun q => by
        simp only [S, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; omega
        · intro hq; exact ⟨q.1, by omega, by ext <;> dsimp <;> omega⟩
      letI : Fintype { q : ℕ × ℕ // q.1 + q.2 = m } :=
        Fintype.ofEquiv S
          { toFun := fun x => ⟨x.val, (hmem x.val).mp x.property⟩
            invFun := fun y => ⟨y.val, (hmem y.val).mpr y.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [tsum_fintype]
      trans ∑ q ∈ S, a q.1 * b q.2
      · refine Finset.sum_bij (fun x _ => x.val) (fun x _ => (hmem x.val).mpr x.property)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun q hq => ⟨⟨q, (hmem q).mp hq⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      · exact Finset.sum_image fun j₁ _ j₂ _ h => (Prod.mk.inj h).1
    exact hbij
  have hc_one : ∑' m, c m = 1 := by
    have := htsum_eq.symm
    rw [ha_one, hb_one, mul_one] at this
    exact this
  refine ⟨c, hc_nn, hc_sum, hc_one, fun z hz => ?_⟩
  have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hprod_c : Summable (fun p : ℕ × ℕ => ((a p.1 : ℂ) * z ^ p.1) * ((b p.2 : ℂ) * z ^ p.2)) :=
    Summable.of_norm_bounded hprod_r fun p => by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (ha_nn p.1), Real.norm_of_nonneg (hb_nn p.2), norm_pow, norm_pow]
      exact mul_le_mul
        (calc a p.1 * ‖z‖ ^ p.1 ≤ a p.1 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hzn) (ha_nn p.1)
          _ = a p.1 := mul_one _)
        (calc b p.2 * ‖z‖ ^ p.2 ≤ b p.2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hzn) (hb_nn p.2)
          _ = b p.2 := mul_one _)
        (mul_nonneg (hb_nn p.2) (pow_nonneg (norm_nonneg z) p.2)) (ha_nn p.1)
  have hcp := (hf z hz).summable.tsum_mul_tsum_eq_tsum_sum_range (hg z hz).summable hprod_c
  rw [(hf z hz).tsum_eq, (hg z hz).tsum_eq] at hcp
  have hcsum : Summable (fun m : ℕ =>
      ∑ j ∈ Finset.range (m + 1), ((a j : ℂ) * z ^ j) * ((b (m - j) : ℂ) * z ^ (m - j))) :=
    Summable.of_norm_bounded hc_sum fun m => by
      calc ‖∑ j ∈ Finset.range (m + 1), ((a j : ℂ) * z ^ j) * ((b (m - j) : ℂ) * z ^ (m - j))‖
          ≤ ∑ j ∈ Finset.range (m + 1), ‖((a j : ℂ) * z ^ j) * ((b (m - j) : ℂ) * z ^ (m - j))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (m + 1), a j * b (m - j) := Finset.sum_le_sum fun j _ => by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (ha_nn j), Real.norm_of_nonneg (hb_nn (m - j)), norm_pow, norm_pow]
            exact mul_le_mul
              (calc a j * ‖z‖ ^ j ≤ a j * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hzn) (ha_nn j)
                _ = a j := mul_one _)
              (calc b (m - j) * ‖z‖ ^ (m - j) ≤ b (m - j) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hzn) (hb_nn (m - j))
                _ = b (m - j) := mul_one _)
              (mul_nonneg (hb_nn (m - j)) (pow_nonneg (norm_nonneg z) (m - j))) (ha_nn j)
  have hterm : (fun m : ℕ =>
      ∑ j ∈ Finset.range (m + 1), ((a j : ℂ) * z ^ j) * ((b (m - j) : ℂ) * z ^ (m - j))) =
      (fun m : ℕ => (c m : ℂ) * z ^ m) := by
    funext m
    dsimp only [c]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show ((a j : ℂ) * z ^ j) * ((b (m - j) : ℂ) * z ^ (m - j)) =
        (a j : ℂ) * (b (m - j) : ℂ) * (z ^ j * z ^ (m - j)) by ring,
      ← pow_add, Nat.add_sub_of_le hle]
  rw [hterm] at hcsum hcp
  rw [hcp]; exact hcsum.hasSum

private lemma inFApprox_props (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) {f : ℂ → ℂ}
    (hf : InFApprox p f) :
    DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    ContinuousOn f (Metric.closedBall 0 1) ∧
    ∃ a : ℕ → ℝ, (∀ m, 0 ≤ a m) ∧ Summable a ∧ (∑' m, a m = 1) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, HasSum (fun m : ℕ => (a m : ℂ) * z ^ m) (f z) := by
  obtain ⟨n, gs, hgs, heq⟩ := hf
  have hfeq : f = fun z => ∏ i : Fin n, gs i z := funext heq
  rw [hfeq]
  clear f heq hfeq
  induction n with
  | zero =>
    refine ⟨differentiableOn_const 1, continuousOn_const, fun m => if m = 0 then (1 : ℝ) else 0,
      fun m => by dsimp only; split_ifs <;> norm_num,
      summable_of_ne_finset_zero (s := {0}) (fun m hm => by simp_all),
      by rw [tsum_eq_single 0 (fun m hm => by simp [hm])]; simp,
      fun z _ => by
        simpa using hasSum_single 0 (fun m hm => by simp [hm] : ∀ m ≠ 0,
          (((if m = 0 then (1 : ℝ) else 0) : ℝ) : ℂ) * z ^ m = 0)⟩
  | succ n ih =>
    have hhead := basicFactor_props p hp0 hp1 (hgs 0)
    have htail := ih (fun i => gs i.succ) (fun i => hgs i.succ)
    obtain ⟨a, ha_nn, ha_sum, ha_one, ha_hs⟩ := hhead.2.2
    obtain ⟨b, hb_nn, hb_sum, hb_one, hb_hs⟩ := htail.2.2
    have hprod_eq : (fun z : ℂ => ∏ i : Fin (n + 1), gs i z) =
        fun z => gs 0 z * ∏ i : Fin n, gs i.succ z := by
      funext z; exact Fin.prod_univ_succ (fun i => gs i z)
    rw [hprod_eq]
    exact ⟨hhead.1.mul htail.1, hhead.2.1.mul htail.2.1,
      cauchyProd_props ha_nn hb_nn ha_sum hb_sum ha_one hb_one ha_hs hb_hs⟩

private lemma coeff_eq_cauchy_of_hasSum {a : ℕ → ℝ} {f : ℂ → ℂ}
    (ha_nn : ∀ m, 0 ≤ a m) (ha_sum : Summable a)
    (hdiff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hhs : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, HasSum (fun m : ℕ => (a m : ℂ) * z ^ m) (f z))
    (m : ℕ) :
    (a m : ℂ) = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ z in C((0 : ℂ), (1 / 2 : ℝ)), (z⁻¹ ^ m * z⁻¹) * f z := by
  let pa : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun k => (a k : ℂ))
  have hpa_ps : HasFPowerSeriesOnBall f pa 0 (1 / 2 : NNReal) := by
    refine ⟨?_, by norm_num, fun {y} hy => ?_⟩
    · refine le_trans (by norm_num : ((1 / 2 : NNReal) : ENNReal) ≤ 1) ?_
      refine FormalMultilinearSeries.le_radius_of_bound pa (∑' k, a k) fun k => ?_
      simp [pa, FormalMultilinearSeries.ofScalars_norm, abs_of_nonneg (ha_nn k),
        ha_sum.le_tsum k fun j _ => ha_nn j]
    · have hy_mem : y ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm] at hy
        have hlt : ‖y‖ < (1 / 2 : ℝ) := by
          have := (ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg y) ENNReal.coe_ne_top).mp hy
          simpa using this
        linarith
      simpa [pa, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hhs y hy_mem
  have hdc : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) (1 / 2)) :=
    ⟨hdiff.mono (Metric.ball_subset_ball (by norm_num)),
     hdiff.continuousOn.mono (by
       rw [closure_ball 0 (by norm_num : (1 / 2 : ℝ) ≠ 0)]
       exact Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))⟩
  have hcf_ps : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 (1 / 2 : ℝ)) 0 (1 / 2 : NNReal) := by
    have h0 := hasFPowerSeriesOn_cauchy_integral (f := f) (c := 0) (R := (1 / 2 : NNReal))
      ((hdc.continuousOn.mono (by
        rw [closure_ball 0 (by norm_num : (1 / 2 : ℝ) ≠ 0)]
        exact Metric.sphere_subset_closedBall)).circleIntegrable (by norm_num)) (by norm_num)
    refine h0.congr fun w hw => ?_
    have hwb : w ∈ Metric.ball (0 : ℂ) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm] at hw
      have := (ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg w) ENNReal.coe_ne_top).mp hw
      simpa using this
    exact hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hwb
  have heq := hpa_ps.hasFPowerSeriesAt.eq_formalMultilinearSeries hcf_ps.hasFPowerSeriesAt
  have hval := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p m (fun _ => (1 : ℂ))) heq
  dsimp only [pa] at hval
  rw [FormalMultilinearSeries.ofScalars_apply_eq, cauchyPowerSeries_apply] at hval
  simp only [Finset.prod_const_one, one_pow, one_div, smul_eq_mul, mul_one, sub_zero,
    div_eq_mul_inv, mul_pow] at hval
  rw [hval]
  congr 1
  exact circleIntegral.integral_congr (by norm_num) fun z _ => by ring

private lemma part2 (p : ℝ) (Φ : ℂ → ℂ) (hp0 : 0 ≤ p) (hp1 : p < 1) (hΦ : InF p Φ) :
    ∃ a : ℕ → ℝ,
      (∀ m : ℕ, 0 ≤ a m) ∧
      Summable a ∧
      ∑' m : ℕ, a m ≤ 1 ∧
      (∀ m : ℕ, (a m : ℂ) = iteratedDeriv m Φ 0 / (m.factorial : ℂ)) ∧
      TendstoUniformlyOn (fun N z => ∑ m ∈ Finset.range N, (a m : ℂ) * z ^ m) Φ
        atTop (Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨Fs, hFs, hUnif⟩ := hΦ
  have hFprops : ∀ k, DifferentiableOn ℂ (Fs k) (Metric.ball 0 1) ∧
      ContinuousOn (Fs k) (Metric.closedBall 0 1) ∧
      ∃ a : ℕ → ℝ, (∀ m, 0 ≤ a m) ∧ Summable a ∧ (∑' m, a m = 1) ∧
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1, HasSum (fun m : ℕ => (a m : ℂ) * z ^ m) (Fs k z) :=
    fun k => inFApprox_props p hp0 hp1 (hFs k)
  choose aseq ha_nn ha_sum ha_one ha_hs using fun k => (hFprops k).2.2
  have hΦ_cont : ContinuousOn Φ (Metric.closedBall 0 1) :=
    hUnif.continuousOn (Filter.Eventually.of_forall fun k => (hFprops k).2.1).frequently
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball 0 1) :=
    (hUnif.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun k => (hFprops k).1) Metric.isOpen_ball
  let r : ℝ := 1 / 2
  have hr_pos : 0 < r := by norm_num
  have hr_lt1 : r < 1 := by norm_num
  have hsphere_sub : Metric.sphere (0 : ℂ) r ⊆ Metric.closedBall (0 : ℂ) 1 :=
    fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      linarith
  have hcf_conv : ∀ m : ℕ,
      Tendsto (fun k => (aseq k m : ℂ)) atTop
        (𝓝 ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z in C((0 : ℂ), r), (z⁻¹ ^ m * z⁻¹) * Φ z)) := by
    intro m
    have heq_k : ∀ k, (aseq k m : ℂ) = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C((0 : ℂ), r), (z⁻¹ ^ m * z⁻¹) * Fs k z := fun k =>
      coeff_eq_cauchy_of_hasSum (ha_nn k) (ha_sum k) (hFprops k).1 (ha_hs k) m
    simp_rw [heq_k]
    refine Tendsto.const_mul _ ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C : ℝ := 2 * Real.pi * r * (r⁻¹ ^ m * r⁻¹)
    have hC_pos : 0 < C := by positivity
    have hε' : 0 < ε / (2 * C) := div_pos hε (by positivity)
    have hU := Metric.tendstoUniformlyOn_iff.mp (hUnif.mono hsphere_sub) (ε / (2 * C)) hε'
    obtain ⟨N, hN⟩ := eventually_atTop.mp hU
    refine ⟨N, fun k hk => ?_⟩
    have hinv_cont : ContinuousOn (fun z : ℂ => z⁻¹ ^ m * z⁻¹) (Metric.sphere (0 : ℂ) r) :=
      (continuousOn_inv₀.mono fun z hz => by
        intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hz
        exact hr_pos.ne' hz.symm).pow m |>.mul
        (continuousOn_inv₀.mono fun z hz => by
          intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hz
          exact hr_pos.ne' hz.symm)
    have hsub_int : (∮ z in C((0 : ℂ), r), (z⁻¹ ^ m * z⁻¹) * Fs k z) -
        (∮ z in C((0 : ℂ), r), (z⁻¹ ^ m * z⁻¹) * Φ z) =
        ∮ z in C((0 : ℂ), r), (z⁻¹ ^ m * z⁻¹) * (Fs k z - Φ z) := by
      have hi1 : CircleIntegrable (fun z => (z⁻¹ ^ m * z⁻¹) * Fs k z) 0 r :=
        (hinv_cont.mul ((hFprops k).2.1.mono hsphere_sub)).circleIntegrable hr_pos.le
      have hi2 : CircleIntegrable (fun z => (z⁻¹ ^ m * z⁻¹) * Φ z) 0 r :=
        (hinv_cont.mul (hΦ_cont.mono hsphere_sub)).circleIntegrable hr_pos.le
      rw [← circleIntegral.integral_sub hi1 hi2]
      refine circleIntegral.integral_congr hr_pos.le fun z _ => by ring
    have hnorm_le := circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le
      (C := (r⁻¹ ^ m * r⁻¹) * (ε / (2 * C)))
      (f := fun z => (z⁻¹ ^ m * z⁻¹) * (Fs k z - Φ z)) (fun z hz => by
        have hzn : ‖z‖ = r := by rw [Metric.mem_sphere, dist_zero_right] at hz; exact hz
        rw [norm_mul, norm_mul, norm_pow, norm_inv, hzn]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← dist_eq_norm, dist_comm]
        exact (hN k hk z hz).le)
    have hcalc : (r⁻¹ ^ m * r⁻¹ * (ε / (2 * C))) * (2 * Real.pi * r) = ε / 2 := by
      dsimp only [C]; field_simp [hC_pos.ne', Real.pi_pos.ne']
    have hfull : ‖∮ z in C((0 : ℂ), r), (z⁻¹ ^ m * z⁻¹) * (Fs k z - Φ z)‖ ≤ ε / 2 := by
      calc ‖∮ z in C((0 : ℂ), r), (z⁻¹ ^ m * z⁻¹) * (Fs k z - Φ z)‖
          ≤ (r⁻¹ ^ m * r⁻¹ * (ε / (2 * C))) * (2 * Real.pi * r) := by
            have := hnorm_le; rw [show (2 * Real.pi * r) = 2 * Real.pi * r from rfl]; linarith
        _ = ε / 2 := hcalc
    calc dist (∮ z in C((0 : ℂ), r), (z⁻¹ ^ m * z⁻¹) * Fs k z)
          (∮ z in C((0 : ℂ), r), (z⁻¹ ^ m * z⁻¹) * Φ z)
        = ‖(∮ z in C((0 : ℂ), r), (z⁻¹ ^ m * z⁻¹) * Fs k z) -
           (∮ z in C((0 : ℂ), r), (z⁻¹ ^ m * z⁻¹) * Φ z)‖ := dist_eq_norm _ _
      _ = ‖∮ z in C((0 : ℂ), r), (z⁻¹ ^ m * z⁻¹) * (Fs k z - Φ z)‖ := by rw [hsub_int]
      _ ≤ ε / 2 := hfull
      _ < ε := by linarith
  let c : ℕ → ℂ := fun m => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ z in C((0 : ℂ), r), (z⁻¹ ^ m * z⁻¹) * Φ z
  let a : ℕ → ℝ := fun m => (c m).re
  have ha_tend : ∀ m, Tendsto (fun k => aseq k m) atTop (𝓝 (a m)) := fun m => by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (hcf_conv m)
    exact h
  have hc_im : ∀ m, (c m).im = 0 := fun m => by
    have h := Complex.continuous_im.continuousAt.tendsto.comp (hcf_conv m)
    have h0 : Tendsto (fun k => ((aseq k m : ℂ)).im) atTop (𝓝 0) := by simp
    exact tendsto_nhds_unique h h0
  have ha_cast : ∀ m, (a m : ℂ) = c m := fun m =>
    Complex.ext rfl (by simp [hc_im m])
  have ha_lim_nn : ∀ m, 0 ≤ a m := fun m =>
    ge_of_tendsto' (ha_tend m) (fun k => ha_nn k m)
  have hpart_le : ∀ N : ℕ, ∑ m ∈ Finset.range N, a m ≤ 1 := fun N => by
    have hsum_t : Tendsto (fun k => ∑ m ∈ Finset.range N, aseq k m) atTop
        (𝓝 (∑ m ∈ Finset.range N, a m)) :=
      tendsto_finset_sum _ fun m _ => ha_tend m
    refine le_of_tendsto' hsum_t fun k => ?_
    calc ∑ m ∈ Finset.range N, aseq k m ≤ ∑' m, aseq k m :=
          (ha_sum k).sum_le_tsum (Finset.range N) (fun m _ => ha_nn k m)
      _ = 1 := ha_one k
  have ha_lim_sum : Summable a := summable_of_sum_range_le ha_lim_nn hpart_le
  have ha_tsum_le : ∑' m, a m ≤ 1 := Real.tsum_le_of_sum_range_le ha_lim_nn hpart_le
  have hg_unif : TendstoUniformlyOn (fun N z => ∑ m ∈ Finset.range N, (a m : ℂ) * z ^ m)
      (fun z => ∑' m : ℕ, (a m : ℂ) * z ^ m) atTop (Metric.closedBall (0 : ℂ) 1) :=
    tendstoUniformlyOn_tsum_nat ha_lim_sum (fun m z hz => by
      have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_lim_nn m), norm_pow]
      calc a m * ‖z‖ ^ m ≤ a m * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hzn) (ha_lim_nn m)
        _ = a m := mul_one _)
  let g : ℂ → ℂ := fun z => ∑' m : ℕ, (a m : ℂ) * z ^ m
  have hg_cont : ContinuousOn g (Metric.closedBall 0 1) :=
    hg_unif.continuousOn (Filter.Eventually.of_forall fun N =>
      (continuous_finset_sum _ fun m _ => continuous_const.mul (continuous_pow m)).continuousOn).frequently
  have hdc : DiffContOnCl ℂ Φ (Metric.ball (0 : ℂ) r) :=
    ⟨hΦ_diff.mono (Metric.ball_subset_ball hr_lt1.le),
     hΦ_diff.continuousOn.mono (by
       rw [closure_ball 0 hr_pos.ne']
       exact Metric.closedBall_subset_ball hr_lt1)⟩
  have hΦ_ps : HasFPowerSeriesOnBall Φ (cauchyPowerSeries Φ 0 r) 0 (ENNReal.ofReal r) := by
    let rNN : NNReal := ⟨r, hr_pos.le⟩
    have h0 := hasFPowerSeriesOn_cauchy_integral (f := Φ) (c := 0) (R := rNN)
      ((hdc.continuousOn.mono (by
        rw [closure_ball 0 hr_pos.ne']
        exact Metric.sphere_subset_closedBall)).circleIntegrable hr_pos.le) hr_pos
    have h1 : HasFPowerSeriesOnBall Φ (cauchyPowerSeries Φ 0 r) 0 (rNN : ENNReal) :=
      h0.congr fun w hw => by
        have hwb : w ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right]
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm] at hw
          exact (ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg w) ENNReal.coe_ne_top).mp hw
        exact hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hwb
    convert h1 using 1
    exact ENNReal.ofReal_eq_coe_nnreal hr_pos.le
  have hgp_eq_ball_r : Set.EqOn g Φ (Metric.ball (0 : ℂ) r) := by
    intro w hw
    have hw_eb : w ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm]
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hw
    have hsum := hΦ_ps.hasSum (by simpa [Metric.mem_eball, edist_zero_right] using hw_eb)
    have hrew : (fun m : ℕ => cauchyPowerSeries Φ 0 r m fun _ => w) =
        (fun m : ℕ => (a m : ℂ) * w ^ m) := by
      funext m
      rw [ha_cast m]
      dsimp only [c]
      rw [cauchyPowerSeries_apply]
      have hcongr : (∮ z in C((0 : ℂ), r), (w / (z - 0)) ^ m • (z - 0)⁻¹ • Φ z) =
          w ^ m * ∮ z in C((0 : ℂ), r), (z⁻¹ ^ m * z⁻¹) * Φ z := by
        rw [← circleIntegral.integral_const_mul]
        refine circleIntegral.integral_congr hr_pos.le fun z _ => ?_
        simp only [sub_zero, smul_eq_mul, div_eq_mul_inv, mul_pow]; ring
      rw [smul_eq_mul, hcongr]; ring
    rw [hrew] at hsum
    simpa [g] using hsum.tsum_eq
  have hgp_eq_ball : Set.EqOn g Φ (Metric.ball (0 : ℂ) 1) := by
    have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 1) := by
      intro z hz
      have hg_ps : HasFPowerSeriesOnBall g
          (FormalMultilinearSeries.ofScalars ℂ fun m => (a m : ℂ)) 0 1 := by
        refine ⟨?_, by norm_num, fun {y} hy => ?_⟩
        · refine FormalMultilinearSeries.le_radius_of_bound _ (∑' m, a m) fun m => ?_
          simp [FormalMultilinearSeries.ofScalars_norm, abs_of_nonneg (ha_lim_nn m),
            ha_lim_sum.le_tsum m fun j _ => ha_lim_nn j]
        · have hyn : ‖y‖ ≤ 1 := by
            rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm] at hy
            have : ‖y‖ < 1 := by simpa using (ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg y) ENNReal.one_ne_top).mp hy
            exact this.le
          have hs : Summable (fun m : ℕ => (a m : ℂ) * y ^ m) :=
            Summable.of_norm_bounded ha_lim_sum fun m => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_lim_nn m), norm_pow]
              calc a m * ‖y‖ ^ m ≤ a m * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg y) hyn) (ha_lim_nn m)
                _ = a m := mul_one _
          simpa [g, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs.hasSum
      have hz_eb : z ∈ Metric.eball (0 : ℂ) 1 := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm]
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact (ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg z) ENNReal.one_ne_top).mpr (by simpa using hz)
      exact hg_ps.analyticOnNhd z hz_eb
    have hΦ_an : AnalyticOnNhd ℂ Φ (Metric.ball 0 1) :=
      hΦ_diff.analyticOnNhd Metric.isOpen_ball
    exact hg_an.eqOn_of_preconnected_of_frequently_eq hΦ_an (convex_ball 0 1).isPreconnected
      (by simp [Metric.mem_ball])
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr_pos))
        (fun w hw => hgp_eq_ball_r hw)).frequently
  have hgp_eq_cl : Set.EqOn g Φ (Metric.closedBall (0 : ℂ) 1) := by
    have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
      closure_ball 0 one_ne_zero
    exact Set.EqOn.of_subset_closure hgp_eq_ball hg_cont hΦ_cont Metric.ball_subset_closedBall
      (by rw [hcl])
  have hiter : ∀ m : ℕ, (a m : ℂ) = iteratedDeriv m Φ 0 / (m.factorial : ℂ) := by
    intro m
    rw [ha_cast m]
    dsimp only [c]
    have hci := Complex.circleIntegral_one_div_sub_center_pow_smul_of_differentiable_on_off_countable
      (c := (0 : ℂ)) (R := r) (s := ∅) (f := Φ) hr_pos m Set.countable_empty
      (hΦ_cont.mono (Metric.closedBall_subset_closedBall hr_lt1.le))
      (fun z hz => hΦ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball hr_lt1.le hz.1)))
    have hrew : (∮ z in C((0 : ℂ), r), (z⁻¹ ^ m * z⁻¹) * Φ z) =
        ∮ z in C((0 : ℂ), r), (1 / (z - 0) ^ (m + 1)) • Φ z := by
      refine circleIntegral.integral_congr hr_pos.le fun z _ => ?_
      simp [pow_succ, mul_comm]
    rw [hrew, hci, smul_eq_mul]
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp [h2pi, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  exact ⟨a, ha_lim_nn, ha_lim_sum, ha_tsum_le, hiter, hg_unif.congr_right hgp_eq_cl⟩

/-! ### Part 3: Lemma `descent-lem1` -/

private lemma part3 (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    let r : ℝ := α / (1 + α)
    let g : ℝ → ℝ := fun θ => (hRow β ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re
    (∀ θ : ℝ, HasDerivAt g (-(r * Real.sin θ) / (1 + r ^ 2 - 2 * r * Real.cos θ)) θ) ∧
    StrictAntiOn g (Set.Ioo 0 Real.pi) ∧
    StrictMonoOn g (Set.Ioo (-Real.pi) 0) := by
  intro r g
  have hr_pos : 0 < r := div_pos hα (by linarith)
  have hr_lt1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hden_pos : ∀ θ : ℝ, 0 < 1 + r ^ 2 - 2 * r * Real.cos θ := fun θ => by
    have hcos := (abs_le.mp (Real.abs_cos_le_one θ)).2
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr_lt1)]
  have hg_eq : ∀ θ : ℝ, g θ = -(1 / 2) * Real.log (1 + r ^ 2 - 2 * r * Real.cos θ) - β * Real.log r := by
    intro θ
    dsimp only [g, hRow]
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re]
    have hnorm_u : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hnorm_sq : ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
        1 + r ^ 2 - 2 * r * Real.cos θ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hlog1 : Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ =
        (1 / 2) * Real.log (1 + r ^ 2 - 2 * r * Real.cos θ) := by
      have hsq : Real.log (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2) =
          Real.log (1 + r ^ 2 - 2 * r * Real.cos θ) := congrArg Real.log hnorm_sq
      rw [Real.log_pow] at hsq; norm_num at hsq; linarith
    rw [hlog1, hnorm_u]; ring
  have hderiv : ∀ θ : ℝ, HasDerivAt g (-(r * Real.sin θ) / (1 + r ^ 2 - 2 * r * Real.cos θ)) θ := by
    intro θ
    have hinner : HasDerivAt (fun t : ℝ => 1 + r ^ 2 - 2 * r * Real.cos t) (2 * r * Real.sin θ) θ := by
      have h := ((Real.hasDerivAt_cos θ).const_mul (2 * r)).const_sub (1 + r ^ 2)
      exact h.congr_deriv (by ring)
    have hlog := hinner.log (hden_pos θ).ne'
    have hfull := (hlog.const_mul (-(1 / 2 : ℝ))).sub_const (β * Real.log r)
    have hcongr : g = fun t : ℝ => -(1 / 2) * Real.log (1 + r ^ 2 - 2 * r * Real.cos t) - β * Real.log r :=
      funext hg_eq
    rw [hcongr]
    exact hfull.congr_deriv (by field_simp [(hden_pos θ).ne'])
  have hanti : StrictAntiOn g (Set.Ioo 0 Real.pi) :=
    strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi)
      (fun θ _ => (hderiv θ).continuousAt.continuousWithinAt)
      (fun θ hθ => by
        have hθ' : θ ∈ Set.Ioo 0 Real.pi := by simpa [interior_Ioo] using hθ
        rw [(hderiv θ).deriv]
        exact div_neg_of_neg_of_pos
          (neg_neg_of_pos (mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2)))
          (hden_pos θ))
  have hmono : StrictMonoOn g (Set.Ioo (-Real.pi) 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioo (-Real.pi) 0)
      (fun θ _ => (hderiv θ).continuousAt.continuousWithinAt)
      (fun θ hθ => by
        have hθ' : θ ∈ Set.Ioo (-Real.pi) 0 := by simpa [interior_Ioo] using hθ
        rw [(hderiv θ).deriv]
        have hsin_neg : Real.sin θ < 0 := by
          have : 0 < Real.sin (-θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ'.2]) (by linarith [hθ'.1])
          rw [Real.sin_neg] at this; linarith
        exact div_pos (by nlinarith) (hden_pos θ))
  exact ⟨hderiv, hanti, hmono⟩

/-! ### Reusable cubic Taylor remainder lemma on convex sets in `ℂ` -/

private lemma cubic_taylor_bound {f f' f'' f''' : ℂ → ℂ} {D : Set ℂ} {uc u : ℂ} {M₃ : ℝ}
    (hD_conv : Convex ℝ D) (huc : uc ∈ D) (hu : u ∈ D) (hM₃ : 0 ≤ M₃)
    (hf1 : ∀ z ∈ D, HasDerivAt f (f' z) z)
    (hf2 : ∀ z ∈ D, HasDerivAt f' (f'' z) z)
    (hf3 : ∀ z ∈ D, HasDerivAt f'' (f''' z) z)
    (hbd : ∀ z ∈ D, ‖f''' z‖ ≤ M₃)
    (hzero : f' uc = 0) :
    ‖f u - f uc - (f'' uc / 2) * (u - uc) ^ 2‖ ≤ (M₃ / 6) * ‖u - uc‖ ^ 3 := by
  let h : ℂ := u - uc
  let γ : ℝ → ℂ := fun t => uc + (t : ℂ) * h
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D := fun t ht => by
    have : γ t = (1 - t) • uc + t • u := by
      simp only [γ, h, Complex.real_smul]; push_cast; ring
    rw [this]; exact hD_conv huc hu (by linarith [ht.2]) ht.1 (by ring)
  have hγ_d : ∀ t : ℝ, HasDerivAt γ h t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    exact ((h1.mul_const h).const_add uc).congr_deriv (by ring)
  let g : ℝ → ℂ := fun t => f (γ t) - f uc - (f'' uc / 2) * ((t : ℂ) * h) ^ 2
  let g' : ℝ → ℂ := fun t => f' (γ t) * h - f'' uc * (t : ℂ) * h ^ 2
  let g'' : ℝ → ℂ := fun t => (f'' (γ t) - f'' uc) * h ^ 2
  have hg_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht => by
    have hf_c := ((hf1 (γ t) (hγ_mem t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγ_d t)
    have hf_c' : HasDerivAt (fun s : ℝ => f (γ s)) (f' (γ t) * h) t :=
      hf_c.congr_deriv (by simp [mul_comm])
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using HasDerivAt.ofReal_comp (hasDerivAt_id t)
    have hquad := (((h1.mul_const h).pow 2).const_mul (f'' uc / 2))
    exact ((hf_c'.sub_const (f uc)).sub hquad).congr_deriv (by dsimp only [g']; ring)
  have hg'_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t := fun t ht => by
    have hf_c := ((hf2 (γ t) (hγ_mem t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγ_d t)
    have hf_c' : HasDerivAt (fun s : ℝ => f' (γ s)) (f'' (γ t) * h) t :=
      hf_c.congr_deriv (by simp [mul_comm])
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using HasDerivAt.ofReal_comp (hasDerivAt_id t)
    have hlin := (h1.const_mul (f'' uc)).mul_const (h ^ 2)
    exact ((hf_c'.mul_const h).sub hlin).congr_deriv (by dsimp only [g'']; ring)
  have hg''_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g'' t‖ ≤ M₃ * ‖h‖ ^ 3 * t := fun t ht => by
    have hf''_lip : ‖f'' (γ t) - f'' uc‖ ≤ M₃ * ‖γ t - uc‖ :=
      hD_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz => (hf3 z hz).hasDerivWithinAt) (fun z hz => hbd z hz) huc (hγ_mem t ht)
    have hγ_sub : ‖γ t - uc‖ = t * ‖h‖ := by
      simp [γ, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    rw [hγ_sub] at hf''_lip
    dsimp only [g'']
    rw [norm_mul, norm_pow]
    calc ‖f'' (γ t) - f'' uc‖ * ‖h‖ ^ 2 ≤ (M₃ * (t * ‖h‖)) * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hf''_lip (sq_nonneg _)
      _ = M₃ * ‖h‖ ^ 3 * t := by ring
  have hg'_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ M₃ * ‖h‖ ^ 3 * (t ^ 2 / 2) := fun t ht => by
    have hg'_0 : g' 0 = 0 := by simp [g', γ, hzero]
    have hcont : ContinuousOn g'' (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1]
      exact (ContinuousOn.sub
        (fun s hs => (hf3 (γ s) (hγ_mem s ⟨hs.1, le_trans hs.2 ht.2⟩)).continuousAt.comp_continuousWithinAt
          (hγ_d s).continuousAt.continuousWithinAt)
        continuousOn_const).mul continuousOn_const
    have hftc : ∫ s in (0 : ℝ)..t, g'' s = g' t - g' 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hg'_d s ⟨(Set.uIcc_of_le ht.1 ▸ hs).1,
          le_trans (Set.uIcc_of_le ht.1 ▸ hs).2 ht.2⟩)
        (hcont.intervalIntegrable)
    rw [hg'_0, sub_zero] at hftc
    rw [← hftc]
    calc ‖∫ s in (0 : ℝ)..t, g'' s‖
        ≤ ∫ s in (0 : ℝ)..t, ‖g'' s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, M₃ * ‖h‖ ^ 3 * s :=
          intervalIntegral.integral_mono_on ht.1 (hcont.norm.intervalIntegrable)
            ((continuous_const.mul continuous_id).continuousOn.intervalIntegrable)
            (fun s hs => hg''_bd s ⟨hs.1, le_trans hs.2 ht.2⟩)
      _ = M₃ * ‖h‖ ^ 3 * (t ^ 2 / 2) := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hg_0 : g 0 = 0 := by simp [g, γ]
  have hg_1 : g 1 = f u - f uc - (f'' uc / 2) * (u - uc) ^ 2 := by simp [g, γ, h]
  have hg'_cont : ContinuousOn g' (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun s hs => (hg'_d s hs).continuousAt.continuousWithinAt
  have hftc : ∫ s in (0 : ℝ)..1, g' s = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hg_d s ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ hs))
      hg'_cont.intervalIntegrable
  have hgoal_eq : f u - f uc - (f'' uc / 2) * (u - uc) ^ 2 = ∫ s in (0 : ℝ)..1, g' s := by
    rw [hftc, hg_0, sub_zero, hg_1]
  change ‖f u - f uc - (f'' uc / 2) * (u - uc) ^ 2‖ ≤ _
  rw [hgoal_eq]
  calc ‖∫ s in (0 : ℝ)..1, g' s‖
      ≤ ∫ s in (0 : ℝ)..1, ‖g' s‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, M₃ * ‖h‖ ^ 3 * (s ^ 2 / 2) :=
        intervalIntegral.integral_mono_on zero_le_one
          (hg'_cont.norm.intervalIntegrable)
          ((continuous_const.mul ((continuous_pow 2).div_const 2)).continuousOn.intervalIntegrable)
          (fun s hs => hg'_bd s hs)
    _ = (M₃ / 6) * ‖h‖ ^ 3 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow]
        norm_num; ring

/-! ### Part 4: Lemma `Taylor1` -/

private lemma part4_real (α : ℝ) (hα : 0 < α) :
    let uc : ℝ := α / (1 + α)
    0 < uc ∧ uc < 1 ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (hRowReal α) ((1 + α) / (u * (1 - u)) * (u - uc)) u) ∧
    deriv (hRowReal α) uc = 0 ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≠ uc → hRowReal α uc < hRowReal α x) ∧
    HasDerivAt (deriv (hRowReal α)) ((1 + α) ^ 3 / α) uc := by
  intro uc
  have huc0 : 0 < uc := div_pos hα (by linarith)
  have huc1 : uc < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (hRowReal α) ((1 + α) / (u * (1 - u)) * (u - uc)) u := fun u hu => by
    have h1 : HasDerivAt (fun x : ℝ => -Real.log (1 - x)) (1 - u)⁻¹ u := by
      have := ((hasDerivAt_id u).const_sub 1).log (ne_of_gt (by dsimp; linarith [hu.2]))
      exact this.neg.congr_deriv (by dsimp; ring)
    have h2 : HasDerivAt (fun x : ℝ => α * Real.log x) (α / u) u := by
      exact ((Real.hasDerivAt_log hu.1.ne').const_mul α).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by
      dsimp only [uc]
      have hu0 : u ≠ 0 := hu.1.ne'
      have hu1 : 1 - u ≠ 0 := by linarith [hu.2]
      have ha1 : 1 + α ≠ 0 := by linarith
      field_simp [hu0, hu1, ha1]; ring)
  have hd_uc : deriv (hRowReal α) uc = 0 := by
    rw [(hderiv uc ⟨huc0, huc1⟩).deriv]; ring
  have hanti : StrictAntiOn (hRowReal α) (Set.Ioc 0 uc) :=
    strictAntiOn_of_deriv_neg (convex_Ioc 0 uc)
      (fun u hu => (hderiv u ⟨hu.1, lt_of_le_of_lt hu.2 huc1⟩).continuousAt.continuousWithinAt)
      (fun u hu => by
        have hu' : u ∈ Set.Ioo 0 uc := by simpa [interior_Ioc] using hu
        rw [(hderiv u ⟨hu'.1, lt_trans hu'.2 huc1⟩).deriv]
        exact mul_neg_of_pos_of_neg
          (div_pos (by linarith) (mul_pos hu'.1 (by linarith [hu'.2, huc1])))
          (by linarith [hu'.2]))
  have hmono : StrictMonoOn (hRowReal α) (Set.Ico uc 1) :=
    strictMonoOn_of_deriv_pos (convex_Ico uc 1)
      (fun u hu => (hderiv u ⟨lt_of_lt_of_le huc0 hu.1, hu.2⟩).continuousAt.continuousWithinAt)
      (fun u hu => by
        have hu' : u ∈ Set.Ioo uc 1 := by simpa [interior_Ico] using hu
        rw [(hderiv u ⟨lt_trans huc0 hu'.1, hu'.2⟩).deriv]
        exact mul_pos
          (div_pos (by linarith) (mul_pos (lt_trans huc0 hu'.1) (by linarith [hu'.2])))
          (by linarith [hu'.1]))
  have hmin : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≠ uc → hRowReal α uc < hRowReal α x := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti ⟨hx.1, hlt.le⟩ ⟨huc0, le_rfl⟩ hlt
    · exact hmono ⟨le_rfl, huc1⟩ ⟨hgt.le, hx.2⟩ hgt
  have hdd : HasDerivAt (deriv (hRowReal α)) ((1 + α) ^ 3 / α) uc := by
    have hev : deriv (hRowReal α) =ᶠ[𝓝 uc] fun u => (1 + α) / (u * (1 - u)) * (u - uc) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨huc0, huc1⟩] with u hu
      exact (hderiv u hu).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hq : HasDerivAt (fun u : ℝ => (1 + α) / (u * (1 - u))) _ uc :=
      (hasDerivAt_const uc (1 + α)).div
        ((hasDerivAt_id uc).mul ((hasDerivAt_id uc).const_sub 1))
        (mul_pos huc0 (by linarith [huc1])).ne'
    have hl : HasDerivAt (fun u : ℝ => u - uc) 1 uc := (hasDerivAt_id uc).sub_const uc
    exact (hq.mul hl).congr_deriv (by
      dsimp only [uc]
      have ha1 : 1 + α ≠ 0 := by linarith
      field_simp [hα.ne', ha1]; ring)
  exact ⟨huc0, huc1, hderiv, hd_uc, hmin, hdd⟩

private lemma part4_complex (D : Set ℂ) (hD_conv : Convex ℝ D) (hD_comp : IsCompact D)
    (hD_slit : ∀ z ∈ D, z ∈ Complex.slitPlane ∧ (1 : ℂ) - z ∈ Complex.slitPlane) :
    ∃ K : ℝ, 0 < K ∧ ∀ α : ℝ, 0 < α →
      let uc : ℝ := α / (1 + α)
      (uc : ℂ) ∈ D → ∀ u ∈ D,
        ‖hRow α u - hRow α (uc : ℂ) -
          (((1 + α) ^ 3 / (2 * α) : ℝ) : ℂ) * (u - (uc : ℂ)) ^ 2‖ ≤
          K * ‖u - (uc : ℂ)‖ ^ 3 := by
  by_cases hne : D.Nonempty
  · have hz_ne : ∀ z ∈ D, z ≠ 0 := fun z hz h0 => by
      have := (hD_slit z hz).1; simp [h0, Complex.slitPlane] at this
    have h1z_ne : ∀ z ∈ D, (1 : ℂ) - z ≠ 0 := fun z hz h0 => by
      have := (hD_slit z hz).2; simp [h0, Complex.slitPlane] at this
    obtain ⟨z₀, hz₀, hmin0⟩ := hD_comp.exists_isMinOn hne continuous_norm.continuousOn
    obtain ⟨z₁, hz₁, hmin1⟩ := hD_comp.exists_isMinOn hne
      (continuous_const.sub continuous_id).norm.continuousOn
    let δ : ℝ := min ‖z₀‖ ‖(1 : ℂ) - z₁‖
    have hδ_pos : 0 < δ := lt_min (norm_pos_iff.mpr (hz_ne z₀ hz₀)) (norm_pos_iff.mpr (h1z_ne z₁ hz₁))
    have hδ_z : ∀ z ∈ D, δ ≤ ‖z‖ := fun z hz => le_trans (min_le_left _ _) (hmin0 hz)
    have hδ_1z : ∀ z ∈ D, δ ≤ ‖(1 : ℂ) - z‖ := fun z hz => le_trans (min_le_right _ _) (hmin1 hz)
    let M₃ : ℝ := 2 / δ ^ 3 + 2 / δ ^ 4
    refine ⟨M₃ / 6, by positivity, ?_⟩
    intro α hα uc huc_mem u hu_mem
    have ha_bd : α ≤ 1 / δ := by
      have h1 : δ ≤ ‖(1 : ℂ) - (uc : ℂ)‖ := hδ_1z _ huc_mem
      have h2 : (1 : ℂ) - (uc : ℂ) = ((1 / (1 + α) : ℝ) : ℂ) := by
        dsimp only [uc]; push_cast; field_simp [show (1 + α : ℂ) ≠ 0 by exact_mod_cast (show (1 + α) ≠ 0 by linarith)]; ring
      rw [h2, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
      have h3 : 1 + α ≤ 1 / δ := by
        rw [le_div_iff₀ hδ_pos]; have := (le_div_iff₀ (show (0 : ℝ) < 1 + α by linarith)).mp h1; linarith
      linarith
    let f' : ℂ → ℂ := fun z => (1 - z)⁻¹ - (α : ℂ) * z⁻¹
    let f'' : ℂ → ℂ := fun z => (1 - z)⁻¹ ^ 2 + (α : ℂ) * z⁻¹ ^ 2
    let f''' : ℂ → ℂ := fun z => 2 * (1 - z)⁻¹ ^ 3 - 2 * (α : ℂ) * z⁻¹ ^ 3
    have hf1 : ∀ z ∈ D, HasDerivAt (hRow α) (f' z) z := fun z hz => by
      have h1 : HasDerivAt (fun w : ℂ => -Complex.log (1 - w)) (1 - z)⁻¹ z := by
        have := ((hasDerivAt_id z).const_sub 1).clog (hD_slit z hz).2
        exact this.neg.congr_deriv (by simp [div_eq_mul_inv])
      have h2 : HasDerivAt (fun w : ℂ => (α : ℂ) * Complex.log w) ((α : ℂ) * z⁻¹) z :=
        (Complex.hasDerivAt_log (hD_slit z hz).1).const_mul (α : ℂ)
      exact h1.sub h2
    have hf2 : ∀ z ∈ D, HasDerivAt f' (f'' z) z := fun z hz => by
      have h1 := ((hasDerivAt_id z).const_sub 1).inv (h1z_ne z hz)
      have h2 := ((hasDerivAt_id z).inv (hz_ne z hz)).const_mul (α : ℂ)
      exact (h1.sub h2).congr_deriv (by
        dsimp only [f'', Pi.inv_apply, id_eq]; field_simp [h1z_ne z hz, hz_ne z hz]; norm_num)
    have hf3 : ∀ z ∈ D, HasDerivAt f'' (f''' z) z := fun z hz => by
      have h1 := (((hasDerivAt_id z).const_sub 1).inv (h1z_ne z hz)).pow 2
      have h2 := (((hasDerivAt_id z).inv (hz_ne z hz)).pow 2).const_mul (α : ℂ)
      exact (h1.add h2).congr_deriv (by
        dsimp only [f''', Pi.inv_apply, id_eq]
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp [h1z_ne z hz, hz_ne z hz]; ring)
    have hbd : ∀ z ∈ D, ‖f''' z‖ ≤ M₃ := fun z hz => by
      dsimp only [f''', M₃]
      have hzδ := hδ_z z hz
      have h1zδ := hδ_1z z hz
      calc ‖2 * (1 - z)⁻¹ ^ 3 - 2 * (α : ℂ) * z⁻¹ ^ 3‖
          ≤ ‖2 * (1 - z)⁻¹ ^ 3‖ + ‖2 * (α : ℂ) * z⁻¹ ^ 3‖ := norm_sub_le _ _
        _ = 2 * ‖1 - z‖⁻¹ ^ 3 + 2 * α * ‖z‖⁻¹ ^ 3 := by
            simp [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le]
        _ ≤ 2 * δ⁻¹ ^ 3 + 2 * (1 / δ) * δ⁻¹ ^ 3 := add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hδ_pos h1zδ) 3) (by norm_num))
            (mul_le_mul (mul_le_mul_of_nonneg_left ha_bd (by norm_num))
              (pow_le_pow_left₀ (by positivity) (inv_anti₀ hδ_pos hzδ) 3) (by positivity) (by positivity))
        _ = 2 / δ ^ 3 + 2 / δ ^ 4 := by field_simp [hδ_pos.ne']
    have hzero : f' (uc : ℂ) = 0 := by
      dsimp only [f', uc]; push_cast
      have ha1 : (1 : ℂ) + (α : ℂ) ≠ 0 := by exact_mod_cast (show (1 + α) ≠ 0 by linarith)
      have ha0 : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
      field_simp [ha1, ha0]; ring
    have hf2_eq : f'' (uc : ℂ) / 2 = (((1 + α) ^ 3 / (2 * α) : ℝ) : ℂ) := by
      dsimp only [f'', uc]; push_cast
      have ha1 : (1 : ℂ) + (α : ℂ) ≠ 0 := by exact_mod_cast (show (1 + α) ≠ 0 by linarith)
      have ha0 : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
      field_simp [ha1, ha0]; ring
    rw [← hf2_eq]
    exact cubic_taylor_bound hD_conv huc_mem hu_mem (by positivity) hf1 hf2 hf3 hbd hzero
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, one_pos, fun _ _ h => by simp [hne] at h⟩

/-! ### Part 5: Lemma `descent-lem2` -/

private lemma part5 (p β βt : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hβt0 : 0 < βt) (hβt1 : βt < 1) :
    let r : ℝ := (1 - p) * β / (1 - β)
    let g : ℝ → ℝ := fun θ =>
      (hCol p βt ((p : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re
    (∀ θ : ℝ, -Real.pi < θ → θ < Real.pi →
      HasDerivAt g (-Real.sin θ / (β / (1 - β) + (1 - β) / β + 2 * Real.cos θ)) θ) ∧
    StrictAntiOn g (Set.Ioo 0 Real.pi) ∧
    StrictMonoOn g (Set.Ioo (-Real.pi) 0) := by
  intro r g
  let q : ℝ := β / (1 - β)
  have hq_pos : 0 < q := div_pos hβ0 (by linarith)
  have h1p_pos : 0 < 1 - p := by linarith
  have hcos_gt : ∀ θ : ℝ, -Real.pi < θ → θ < Real.pi → -1 < Real.cos θ := fun θ h1 h2 => by
    by_cases h0 : 0 ≤ θ
    · rw [← Real.cos_pi]; exact Real.strictAntiOn_cos ⟨h0, h2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ h2
    · rw [← Real.cos_neg θ, ← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨Real.pi_pos.le, le_rfl⟩ (by linarith)
  have hden_pos : ∀ θ : ℝ, -Real.pi < θ → θ < Real.pi → 0 < 1 + q ^ 2 + 2 * q * Real.cos θ :=
    fun θ h1 h2 => by
      have hc := hcos_gt θ h1 h2
      nlinarith [sq_nonneg (1 - q), hq_pos, hc]
  have hden2_pos : ∀ θ : ℝ, -Real.pi < θ → θ < Real.pi → 0 < q + (1 - β) / β + 2 * Real.cos θ :=
    fun θ h1 h2 => by
      have : q + (1 - β) / β + 2 * Real.cos θ = (1 + q ^ 2 + 2 * q * Real.cos θ) / q := by
        dsimp only [q]; field_simp [hβ0.ne', (show 1 - β ≠ 0 by linarith)]; ring
      rw [this]; exact div_pos (hden_pos θ h1 h2) hq_pos
  have hg_eq : ∀ θ : ℝ, -Real.pi < θ → θ < Real.pi →
      g θ = (1 / 2) * Real.log (1 + q ^ 2 + 2 * q * Real.cos θ) +
      Real.log (1 - p) - βt * Real.log r := by
    intro θ h1 h2
    dsimp only [g, hCol]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re]
    have hnorm_p : ‖(p : ℂ) - ((p : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ = r := by
      rw [show (p : ℂ) - ((p : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos (mul_pos h1p_pos hβ0) (by linarith)).le,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hnorm_sq : ‖(1 : ℂ) - ((p : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 =
        (1 - p) ^ 2 * (1 + q ^ 2 + 2 * q * Real.cos θ) := by
      have hfac : (1 : ℂ) - ((p : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          ((1 - p : ℝ) : ℂ) * (1 + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
        dsimp only [r, q]; push_cast; field_simp [show (1 - (β : ℂ)) ≠ 0 by exact_mod_cast (show 1 - β ≠ 0 by linarith)]; ring
      rw [hfac, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg h1p_pos.le]
      congr 1
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hlog1 : Real.log ‖(1 : ℂ) - ((p : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ =
        Real.log (1 - p) + (1 / 2) * Real.log (1 + q ^ 2 + 2 * q * Real.cos θ) := by
      have hsq : Real.log (‖(1 : ℂ) - ((p : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) =
          Real.log ((1 - p) ^ 2 * (1 + q ^ 2 + 2 * q * Real.cos θ)) := congrArg Real.log hnorm_sq
      rw [Real.log_pow, Real.log_mul (sq_pos_of_pos h1p_pos).ne' (hden_pos θ h1 h2).ne', Real.log_pow] at hsq
      norm_num at hsq; linarith
    rw [hlog1, hnorm_p]; ring
  have hderiv : ∀ θ : ℝ, -Real.pi < θ → θ < Real.pi →
      HasDerivAt g (-Real.sin θ / (q + (1 - β) / β + 2 * Real.cos θ)) θ := by
    intro θ h1 h2
    have hinner : HasDerivAt (fun t : ℝ => 1 + q ^ 2 + 2 * q * Real.cos t) (-(2 * q * Real.sin θ)) θ := by
      have h := ((Real.hasDerivAt_cos θ).const_mul (2 * q)).const_add (1 + q ^ 2)
      exact h.congr_deriv (by ring)
    have hfull := ((hinner.log (hden_pos θ h1 h2).ne').const_mul (1 / 2 : ℝ)).add_const (Real.log (1 - p) - βt * Real.log r)
    have hev : g =ᶠ[𝓝 θ] fun t : ℝ => (1 / 2) * Real.log (1 + q ^ 2 + 2 * q * Real.cos t) +
        (Real.log (1 - p) - βt * Real.log r) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with t ht
      rw [hg_eq t ht.1 ht.2]; ring
    exact (hfull.congr_deriv (by
      have hqeq : q + (1 - β) / β + 2 * Real.cos θ = (1 + q ^ 2 + 2 * q * Real.cos θ) / q := by
        dsimp only [q]; field_simp [hβ0.ne', (show 1 - β ≠ 0 by linarith)]; ring
      rw [hqeq]; field_simp [(hden_pos θ h1 h2).ne', hq_pos.ne'])).congr_of_eventuallyEq hev
  have hanti : StrictAntiOn g (Set.Ioo 0 Real.pi) :=
    strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi)
      (fun θ hθ => (hderiv θ (by linarith [hθ.1, Real.pi_pos]) hθ.2).continuousAt.continuousWithinAt)
      (fun θ hθ => by
        have hθ' : θ ∈ Set.Ioo 0 Real.pi := by simpa [interior_Ioo] using hθ
        rw [(hderiv θ (by linarith [hθ'.1, Real.pi_pos]) hθ'.2).deriv]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2))
          (hden2_pos θ (by linarith [hθ'.1, Real.pi_pos]) hθ'.2))
  have hmono : StrictMonoOn g (Set.Ioo (-Real.pi) 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioo (-Real.pi) 0)
      (fun θ hθ => (hderiv θ hθ.1 (by linarith [hθ.2, Real.pi_pos])).continuousAt.continuousWithinAt)
      (fun θ hθ => by
        have hθ' : θ ∈ Set.Ioo (-Real.pi) 0 := by simpa [interior_Ioo] using hθ
        rw [(hderiv θ hθ'.1 (by linarith [hθ'.2, Real.pi_pos])).deriv]
        have hsin_neg : Real.sin θ < 0 := by
          have : 0 < Real.sin (-θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ'.2]) (by linarith [hθ'.1])
          rw [Real.sin_neg] at this; linarith
        exact div_pos (by linarith) (hden2_pos θ hθ'.1 (by linarith [hθ'.2, Real.pi_pos])))
  exact ⟨hderiv, hanti, hmono⟩

/-! ### Part 6: Lemma `Taylor2` -/

private lemma part6_real (p β : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let uc : ℝ := (p - β) / (1 - β)
    uc < p ∧
    (∀ u : ℝ, u < p → HasDerivAt (hColReal p β) ((1 - β) * (u - uc) / ((1 - u) * (p - u))) u) ∧
    deriv (hColReal p β) uc = 0 ∧
    (∀ x : ℝ, x < p → x ≠ uc → hColReal p β uc < hColReal p β x) ∧
    HasDerivAt (deriv (hColReal p β)) ((1 - β) ^ 3 / (β * (1 - p) ^ 2)) uc := by
  intro uc
  have huc_lt : uc < p := by
    dsimp only [uc]; rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hderiv : ∀ u : ℝ, u < p →
      HasDerivAt (hColReal p β) ((1 - β) * (u - uc) / ((1 - u) * (p - u))) u := fun u hu => by
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - u)⁻¹) u := by
      have := ((hasDerivAt_id u).const_sub 1).log (ne_of_gt (by dsimp; linarith))
      exact this.congr_deriv (by dsimp; ring)
    have h2 : HasDerivAt (fun x : ℝ => β * Real.log (p - x)) (-(β / (p - u))) u := by
      have := (((hasDerivAt_id u).const_sub p).log (ne_of_gt (by dsimp; linarith))).const_mul β
      exact this.congr_deriv (by dsimp; ring)
    exact (h1.sub h2).congr_deriv (by
      dsimp only [uc]
      have h1u : 1 - u ≠ 0 := by linarith
      have hpu : p - u ≠ 0 := by linarith
      have h1b : 1 - β ≠ 0 := by linarith
      field_simp [h1u, hpu, h1b]; ring)
  have hd_uc : deriv (hColReal p β) uc = 0 := by
    rw [(hderiv uc huc_lt).deriv]; ring
  have hanti : StrictAntiOn (hColReal p β) (Set.Iic uc) :=
    strictAntiOn_of_deriv_neg (convex_Iic uc)
      (fun u hu => (hderiv u (lt_of_le_of_lt hu huc_lt)).continuousAt.continuousWithinAt)
      (fun u hu => by
        have hu' : u < uc := by simpa [interior_Iic] using hu
        rw [(hderiv u (lt_trans hu' huc_lt)).deriv]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
          (mul_pos (by linarith [hu', huc_lt, hp1]) (by linarith [hu', huc_lt])))
  have hmono : StrictMonoOn (hColReal p β) (Set.Ico uc p) :=
    strictMonoOn_of_deriv_pos (convex_Ico uc p)
      (fun u hu => (hderiv u hu.2).continuousAt.continuousWithinAt)
      (fun u hu => by
        have hu' : u ∈ Set.Ioo uc p := by simpa [interior_Ico] using hu
        rw [(hderiv u hu'.2).deriv]
        exact div_pos (mul_pos (by linarith) (by linarith [hu'.1]))
          (mul_pos (by linarith [hu'.2, hp1]) (by linarith [hu'.2])))
  have hmin : ∀ x : ℝ, x < p → x ≠ uc → hColReal p β uc < hColReal p β x := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti (Set.mem_Iic.mpr hlt.le) (Set.mem_Iic.mpr le_rfl) hlt
    · exact hmono ⟨le_rfl, huc_lt⟩ ⟨hgt.le, hx⟩ hgt
  have hdd : HasDerivAt (deriv (hColReal p β)) ((1 - β) ^ 3 / (β * (1 - p) ^ 2)) uc := by
    have hev : deriv (hColReal p β) =ᶠ[𝓝 uc] fun u => (1 - β) * (u - uc) / ((1 - u) * (p - u)) := by
      filter_upwards [isOpen_Iio.mem_nhds huc_lt] with u hu
      exact (hderiv u hu).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hnum : HasDerivAt (fun u : ℝ => (1 - β) * (u - uc)) (1 - β) uc := by
      simpa using ((hasDerivAt_id uc).sub_const uc).const_mul (1 - β)
    have hden : HasDerivAt (fun u : ℝ => (1 - u) * (p - u)) _ uc :=
      ((hasDerivAt_id uc).const_sub 1).mul ((hasDerivAt_id uc).const_sub p)
    have h1uc : 1 - uc ≠ 0 := by linarith [hp1, huc_lt]
    have hpuc : p - uc ≠ 0 := by linarith [huc_lt]
    have h1uc_eq : 1 - uc = (1 - p) / (1 - β) := by
      dsimp only [uc]; field_simp [show 1 - β ≠ 0 by linarith]; ring
    have hpuc_eq : p - uc = β * (1 - p) / (1 - β) := by
      dsimp only [uc]; field_simp [show 1 - β ≠ 0 by linarith]; ring
    exact (hnum.div hden (mul_ne_zero h1uc hpuc)).congr_deriv (by
      rw [h1uc_eq, hpuc_eq]
      have h1b : 1 - β ≠ 0 := by linarith
      have h1p : 1 - p ≠ 0 := by linarith
      field_simp [hβ0.ne', h1b, h1p]; ring)
  exact ⟨huc_lt, hderiv, hd_uc, hmin, hdd⟩

private lemma part6_complex (p : ℝ) (D : Set ℂ) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hD_conv : Convex ℝ D) (hD_comp : IsCompact D)
    (hD_slit : ∀ z ∈ D, (1 : ℂ) - z ∈ Complex.slitPlane ∧ (p : ℂ) - z ∈ Complex.slitPlane) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, 0 < β → β < 1 →
      let uc : ℝ := (p - β) / (1 - β)
      (uc : ℂ) ∈ D → ∀ u ∈ D,
        ‖hCol p β u - hCol p β (uc : ℂ) -
          (((1 - β) ^ 3 / (2 * β * (1 - p) ^ 2) : ℝ) : ℂ) * (u - (uc : ℂ)) ^ 2‖ ≤
          K * ‖u - (uc : ℂ)‖ ^ 3 := by
  by_cases hne : D.Nonempty
  · have h1z_ne : ∀ z ∈ D, (1 : ℂ) - z ≠ 0 := fun z hz h0 => by
      have := (hD_slit z hz).1; simp [h0, Complex.slitPlane] at this
    have hpz_ne : ∀ z ∈ D, (p : ℂ) - z ≠ 0 := fun z hz h0 => by
      have := (hD_slit z hz).2; simp [h0, Complex.slitPlane] at this
    obtain ⟨z₀, hz₀, hmin0⟩ := hD_comp.exists_isMinOn hne
      (continuous_const.sub continuous_id).norm.continuousOn
    obtain ⟨z₁, hz₁, hmin1⟩ := hD_comp.exists_isMinOn hne
      (continuous_const.sub continuous_id).norm.continuousOn
    let δ : ℝ := min ‖(1 : ℂ) - z₀‖ ‖(p : ℂ) - z₁‖
    have hδ_pos : 0 < δ := lt_min (norm_pos_iff.mpr (h1z_ne z₀ hz₀)) (norm_pos_iff.mpr (hpz_ne z₁ hz₁))
    have hδ_1z : ∀ z ∈ D, δ ≤ ‖(1 : ℂ) - z‖ := fun z hz => le_trans (min_le_left _ _) (hmin0 hz)
    have hδ_pz : ∀ z ∈ D, δ ≤ ‖(p : ℂ) - z‖ := fun z hz => le_trans (min_le_right _ _) (hmin1 hz)
    let M₃ : ℝ := 4 / δ ^ 3
    refine ⟨M₃ / 6, by positivity, ?_⟩
    intro β hβ0 hβ1 uc huc_mem u hu_mem
    let f' : ℂ → ℂ := fun z => -(1 - z)⁻¹ + (β : ℂ) * ((p : ℂ) - z)⁻¹
    let f'' : ℂ → ℂ := fun z => -(1 - z)⁻¹ ^ 2 + (β : ℂ) * ((p : ℂ) - z)⁻¹ ^ 2
    let f''' : ℂ → ℂ := fun z => -2 * (1 - z)⁻¹ ^ 3 + 2 * (β : ℂ) * ((p : ℂ) - z)⁻¹ ^ 3
    have hf1 : ∀ z ∈ D, HasDerivAt (hCol p β) (f' z) z := fun z hz => by
      have h1 : HasDerivAt (fun w : ℂ => Complex.log (1 - w)) (-(1 - z)⁻¹) z := by
        have := ((hasDerivAt_id z).const_sub 1).clog (hD_slit z hz).1
        exact this.congr_deriv (by simp [div_eq_mul_inv])
      have h2 : HasDerivAt (fun w : ℂ => (β : ℂ) * Complex.log ((p : ℂ) - w))
          (-((β : ℂ) * ((p : ℂ) - z)⁻¹)) z := by
        have := (((hasDerivAt_id z).const_sub (p : ℂ)).clog (hD_slit z hz).2).const_mul (β : ℂ)
        exact this.congr_deriv (by simp [div_eq_mul_inv])
      exact (h1.sub h2).congr_deriv (by dsimp only [f']; ring)
    have hf2 : ∀ z ∈ D, HasDerivAt f' (f'' z) z := fun z hz => by
      have h1 := (((hasDerivAt_id z).const_sub 1).inv (h1z_ne z hz)).neg
      have h2 := (((hasDerivAt_id z).const_sub (p : ℂ)).inv (hpz_ne z hz)).const_mul (β : ℂ)
      exact (h1.add h2).congr_deriv (by
        dsimp only [f'', Pi.inv_apply, id_eq]; field_simp [h1z_ne z hz, hpz_ne z hz])
    have hf3 : ∀ z ∈ D, HasDerivAt f'' (f''' z) z := fun z hz => by
      have h1 := ((((hasDerivAt_id z).const_sub 1).inv (h1z_ne z hz)).pow 2).neg
      have h2 := ((((hasDerivAt_id z).const_sub (p : ℂ)).inv (hpz_ne z hz)).pow 2).const_mul (β : ℂ)
      exact (h1.add h2).congr_deriv (by
        dsimp only [f''', Pi.inv_apply, id_eq]
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp [h1z_ne z hz, hpz_ne z hz])
    have hbd : ∀ z ∈ D, ‖f''' z‖ ≤ M₃ := fun z hz => by
      dsimp only [f''', M₃]
      have h1 := hδ_1z z hz
      have h2 := hδ_pz z hz
      calc ‖-2 * (1 - z)⁻¹ ^ 3 + 2 * (β : ℂ) * ((p : ℂ) - z)⁻¹ ^ 3‖
          ≤ ‖-2 * (1 - z)⁻¹ ^ 3‖ + ‖2 * (β : ℂ) * ((p : ℂ) - z)⁻¹ ^ 3‖ := norm_add_le _ _
        _ = 2 * ‖1 - z‖⁻¹ ^ 3 + 2 * β * ‖(p : ℂ) - z‖⁻¹ ^ 3 := by
            simp [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
        _ ≤ 2 * δ⁻¹ ^ 3 + 2 * 1 * δ⁻¹ ^ 3 := add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hδ_pos h1) 3) (by norm_num))
            (mul_le_mul (mul_le_mul_of_nonneg_left hβ1.le (by norm_num))
              (pow_le_pow_left₀ (by positivity) (inv_anti₀ hδ_pos h2) 3) (by positivity) (by norm_num))
        _ = 4 / δ ^ 3 := by field_simp [hδ_pos.ne']; norm_num
    have h1b : (1 : ℂ) - (β : ℂ) ≠ 0 := by exact_mod_cast (show 1 - β ≠ 0 by linarith)
    have h1p : (1 : ℂ) - (p : ℂ) ≠ 0 := by exact_mod_cast (show 1 - p ≠ 0 by linarith)
    have hb0 : (β : ℂ) ≠ 0 := by exact_mod_cast hβ0.ne'
    have h1uc_c : (1 : ℂ) - (uc : ℂ) = (1 - (p : ℂ)) / (1 - (β : ℂ)) := by
      dsimp only [uc]; push_cast; field_simp [h1b]; ring
    have hpuc_c : (p : ℂ) - (uc : ℂ) = (β : ℂ) * (1 - (p : ℂ)) / (1 - (β : ℂ)) := by
      dsimp only [uc]; push_cast; field_simp [h1b]; ring
    have hzero : f' (uc : ℂ) = 0 := by
      dsimp only [f']; rw [h1uc_c, hpuc_c]; field_simp [h1b, h1p, hb0]; ring
    have hf2_eq : f'' (uc : ℂ) / 2 = (((1 - β) ^ 3 / (2 * β * (1 - p) ^ 2) : ℝ) : ℂ) := by
      dsimp only [f'']; rw [h1uc_c, hpuc_c]; push_cast; field_simp [h1b, h1p, hb0]; ring
    rw [← hf2_eq]
    exact cubic_taylor_bound hD_conv huc_mem hu_mem (by positivity) hf1 hf2 hf3 hbd hzero
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, one_pos, fun _ _ _ h => by simp [hne] at h⟩

/-! ### Part 7: Lemma `gaussian` corrected identity and refutation -/

private noncomputable def hermiteMonic : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => Polynomial.X * hermiteMonic m - (hermiteMonic m).derivative

private lemma hermiteMonic_deg_monic (m : ℕ) :
    (hermiteMonic m).natDegree = m ∧ (hermiteMonic m).Monic := by
  induction m with
  | zero => exact ⟨Polynomial.natDegree_one, Polynomial.monic_one⟩
  | succ m ih =>
    have hdeg1 : (Polynomial.X * hermiteMonic m).natDegree = m + 1 := by
      rw [Polynomial.natDegree_X_mul ih.2.ne_zero, ih.1]
    have hdeg2 : ((hermiteMonic m).derivative).natDegree < m + 1 := by
      by_cases hm : m = 0
      · subst hm; simp [show hermiteMonic 0 = 1 from rfl]
      · calc ((hermiteMonic m).derivative).natDegree ≤ (hermiteMonic m).natDegree - 1 :=
              Polynomial.natDegree_derivative_le _
          _ = m - 1 := by rw [ih.1]
          _ < m + 1 := by omega
    have hmon1 : (Polynomial.X * hermiteMonic m).Monic := Polynomial.monic_X.mul ih.2
    refine ⟨?_, ?_⟩
    · dsimp only [hermiteMonic]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [hdeg1]; exact hdeg2), hdeg1]
    · dsimp only [hermiteMonic]
      exact hmon1.sub_of_left (Polynomial.degree_lt_degree (by rw [hdeg1]; exact hdeg2))

private lemma integrable_pow_mul_gauss (σ x : ℝ) (hσ : 0 < σ) (m : ℕ) :
    Integrable (fun t : ℝ => (Complex.I * (t : ℂ)) ^ m *
      Complex.exp (-(σ : ℂ) * (x : ℂ) * (Complex.I * (t : ℂ)) -
        (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) volume := by
  have hre : ∀ t : ℝ, ‖(Complex.I * (t : ℂ)) ^ m *
      Complex.exp (-(σ : ℂ) * (x : ℂ) * (Complex.I * (t : ℂ)) -
        (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)‖ = |t| ^ m * Real.exp (-(σ ^ 2 / 2) * t ^ 2) := fun t => by
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_exp]
    congr 2
    rw [show (-(σ : ℂ) * (x : ℂ) * (Complex.I * (t : ℂ)) - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) =
        ((-(σ ^ 2 / 2 * t ^ 2) : ℝ) : ℂ) + ((-(σ * x * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hdom : Integrable (fun t : ℝ => |t| ^ m * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) volume := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_sq (show 0 < σ ^ 2 / 2 by positivity)
      (show (-1 : ℝ) < (m : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) m])
    have h2 : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) (Set.Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr
        (h1.congr_fun (fun t _ => by simp [Real.rpow_natCast]) measurableSet_Ioi)
    rw [← integrableOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · have hneg : IntegrableOn (fun t : ℝ => (-t) ^ m * Real.exp (-(σ ^ 2 / 2) * (-t) ^ 2)) (Set.Iic 0) := by
        have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (f := fun t : ℝ => t ^ m * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) (s := Set.Ici 0)
          (Homeomorph.neg ℝ).measurableEmbedding
        have hset : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by ext t; simp
        rw [hset] at hmp
        exact hmp.mpr h2
      exact hneg.congr_fun (fun t ht => by rw [abs_of_nonpos ht]; ring_nf) measurableSet_Iic
    · exact h2.congr_fun (fun t ht => by rw [abs_of_nonneg ht]) measurableSet_Ici
  exact hdom.mono' (by fun_prop) (Eventually.of_forall fun t => by rw [hre t])

private lemma gaussian_moment_eq (σ : ℝ) (hσ : 0 < σ) (m : ℕ) :
    ∀ x : ℝ,
      ∫ t : ℝ, (Complex.I * (t : ℂ)) ^ m *
        Complex.exp (-(σ : ℂ) * (x : ℂ) * (Complex.I * (t : ℂ)) -
          (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) =
      ((Real.sqrt (2 * Real.pi) * σ ^ (-(m : ℤ) - 1) * Real.exp (-(x ^ 2 / 2)) *
        (hermiteMonic m).eval x : ℝ) : ℂ) := by
  induction m with
  | zero =>
    intro x
    have hf := fourierIntegral_gaussian (b := ((σ ^ 2 / 2 : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; positivity) (-(σ : ℂ) * (x : ℂ))
    have hrew : (fun t : ℝ => (Complex.I * (t : ℂ)) ^ 0 *
        Complex.exp (-(σ : ℂ) * (x : ℂ) * (Complex.I * (t : ℂ)) -
          (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) =
        fun t : ℝ => Complex.exp (Complex.I * (-(σ : ℂ) * (x : ℂ)) * (t : ℂ)) *
          Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
      funext t; rw [pow_zero, one_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hrew, hf]
    have hbase : (Real.pi : ℂ) / ((σ ^ 2 / 2 : ℝ) : ℂ) = ((2 * Real.pi / σ ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hσ.ne']
    rw [hbase, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi / σ ^ 2),
      ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_sq hσ.le]
    have hexp_eq : -((-(σ : ℂ) * (x : ℂ)) ^ 2) / (4 * ((σ ^ 2 / 2 : ℝ) : ℂ)) =
        ((-(x ^ 2 / 2) : ℝ) : ℂ) := by
      push_cast; field_simp [hσ.ne']; ring
    rw [hexp_eq, ← Complex.ofReal_exp]
    simp [hermiteMonic, zpow_neg_one]; push_cast; ring
  | succ m ih =>
    intro x
    let F : ℝ → ℝ → ℂ := fun y t => (Complex.I * (t : ℂ)) ^ m *
      Complex.exp (-(σ : ℂ) * (y : ℂ) * (Complex.I * (t : ℂ)) -
        (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)
    let F' : ℝ → ℝ → ℂ := fun y t => (-(σ : ℂ)) * (Complex.I * (t : ℂ)) ^ (m + 1) *
      Complex.exp (-(σ : ℂ) * (y : ℂ) * (Complex.I * (t : ℂ)) -
        (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)
    have hdom_int : Integrable (fun t : ℝ => σ * (|t| ^ (m + 1) *
        Real.exp (-(σ ^ 2 / 2) * t ^ 2))) volume := by
      have h := integrable_pow_mul_gauss σ 0 hσ (m + 1)
      have hn : Integrable (fun t : ℝ => ‖(Complex.I * (t : ℂ)) ^ (m + 1) *
          Complex.exp (-(σ : ℂ) * ((0 : ℝ) : ℂ) * (Complex.I * (t : ℂ)) -
            (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)‖) volume := h.norm
      have heq : (fun t : ℝ => ‖(Complex.I * (t : ℂ)) ^ (m + 1) *
          Complex.exp (-(σ : ℂ) * ((0 : ℝ) : ℂ) * (Complex.I * (t : ℂ)) -
            (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)‖) =
          fun t : ℝ => |t| ^ (m + 1) * Real.exp (-(σ ^ 2 / 2) * t ^ 2) := by
        funext t
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_exp]
        congr 2; simp [sq]; ring
      rw [heq] at hn; exact hn.const_mul σ
    have hderiv_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := F) (F' := F') (x₀ := x) (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun y => (integrable_pow_mul_gauss σ y hσ m).aestronglyMeasurable)
      (integrable_pow_mul_gauss σ x hσ m)
      (by
        have h := (integrable_pow_mul_gauss σ x hσ (m + 1)).const_mul (-(σ : ℂ))
        exact (h.congr (Eventually.of_forall fun t => by dsimp only [F']; ring)).aestronglyMeasurable)
      (Eventually.of_forall fun t y _ => by
        dsimp only [F']
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hσ.le,
          norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_exp]
        have hre : (-(σ : ℂ) * (y : ℂ) * (Complex.I * (t : ℂ)) -
            (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2).re = -(σ ^ 2 / 2) * t ^ 2 := by
          rw [show (-(σ : ℂ) * (y : ℂ) * (Complex.I * (t : ℂ)) - (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) =
              ((-(σ ^ 2 / 2 * t ^ 2) : ℝ) : ℂ) + ((-(σ * y * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          ring
        rw [hre, Real.norm_eq_abs, mul_assoc])
      hdom_int
      (Eventually.of_forall fun t y _ => by
        dsimp only [F, F']
        have h1 : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 y := by
          simpa using HasDerivAt.ofReal_comp (hasDerivAt_id y)
        have harg : HasDerivAt (fun w : ℝ => -(σ : ℂ) * (w : ℂ) * (Complex.I * (t : ℂ)) -
            (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) (-(σ : ℂ) * (Complex.I * (t : ℂ))) y := by
          exact (((h1.const_mul (-(σ : ℂ))).mul_const (Complex.I * (t : ℂ))).sub_const _).congr_deriv (by ring)
        exact (harg.cexp.const_mul ((Complex.I * (t : ℂ)) ^ m)).congr_deriv (by rw [pow_succ]; ring))
    have hfun_eq : (fun y : ℝ => ∫ t : ℝ, F y t) = fun y : ℝ =>
        ((Real.sqrt (2 * Real.pi) * σ ^ (-(m : ℤ) - 1) * Real.exp (-(y ^ 2 / 2)) *
          (hermiteMonic m).eval y : ℝ) : ℂ) := funext ih
    rw [hfun_eq] at hderiv_int
    have hrhs_d : HasDerivAt (fun y : ℝ =>
        ((Real.sqrt (2 * Real.pi) * σ ^ (-(m : ℤ) - 1) * Real.exp (-(y ^ 2 / 2)) *
          (hermiteMonic m).eval y : ℝ) : ℂ))
        ((-(Real.sqrt (2 * Real.pi) * σ ^ (-(m : ℤ) - 1) * Real.exp (-(x ^ 2 / 2)) *
          (hermiteMonic (m + 1)).eval x) : ℝ) : ℂ) x := by
      have hexp_d : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
          (-x * Real.exp (-(x ^ 2 / 2))) x := by
        have h := (((hasDerivAt_pow 2 x).div_const 2).neg).exp
        exact h.congr_deriv (by norm_num; ring)
      have hpoly_d : HasDerivAt (fun y : ℝ => (hermiteMonic m).eval y)
          ((hermiteMonic m).derivative.eval x) x := (hermiteMonic m).hasDerivAt x
      have hprod_d := ((hexp_d.mul hpoly_d).const_mul (Real.sqrt (2 * Real.pi) * σ ^ (-(m : ℤ) - 1)))
      have hreal_d : HasDerivAt (fun y : ℝ =>
          Real.sqrt (2 * Real.pi) * σ ^ (-(m : ℤ) - 1) * Real.exp (-(y ^ 2 / 2)) *
            (hermiteMonic m).eval y)
          (-(Real.sqrt (2 * Real.pi) * σ ^ (-(m : ℤ) - 1) * Real.exp (-(x ^ 2 / 2)) *
            (hermiteMonic (m + 1)).eval x)) x := by
        have hfun : (fun y : ℝ =>
            Real.sqrt (2 * Real.pi) * σ ^ (-(m : ℤ) - 1) *
              (Real.exp (-(y ^ 2 / 2)) * (hermiteMonic m).eval y)) =
            (fun y : ℝ => Real.sqrt (2 * Real.pi) * σ ^ (-(m : ℤ) - 1) * Real.exp (-(y ^ 2 / 2)) *
              (hermiteMonic m).eval y) := by funext y; ring
        rw [← hfun]
        exact hprod_d.congr_deriv (by
          dsimp only [hermiteMonic]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]; ring)
      exact HasDerivAt.ofReal_comp hreal_d
    have heq_d := hderiv_int.2.unique hrhs_d
    have hpull : (∫ t : ℝ, F' x t) = (-(σ : ℂ)) *
        ∫ t : ℝ, (Complex.I * (t : ℂ)) ^ (m + 1) *
          Complex.exp (-(σ : ℂ) * (x : ℂ) * (Complex.I * (t : ℂ)) -
            (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) := by
      dsimp only [F']
      rw [← integral_const_mul]
      congr 1; funext t; ring
    rw [hpull] at heq_d
    have hσc : (-(σ : ℂ)) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hσ.ne')
    have hpow : σ ^ (-(m : ℤ) - 1) / σ = σ ^ (-((m + 1 : ℕ) : ℤ) - 1) := by
      rw [div_eq_mul_inv, ← zpow_neg_one σ, ← zpow_add₀ hσ.ne']
      congr 1; push_cast; ring
    calc ∫ t : ℝ, (Complex.I * (t : ℂ)) ^ (m + 1) *
            Complex.exp (-(σ : ℂ) * (x : ℂ) * (Complex.I * (t : ℂ)) -
              (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)
        = ((-(Real.sqrt (2 * Real.pi) * σ ^ (-(m : ℤ) - 1) * Real.exp (-(x ^ 2 / 2)) *
            (hermiteMonic (m + 1)).eval x) : ℝ) : ℂ) / (-(σ : ℂ)) :=
          (eq_div_iff_mul_eq hσc).mpr (by rw [mul_comm]; exact heq_d)
      _ = ((Real.sqrt (2 * Real.pi) * (σ ^ (-(m : ℤ) - 1) / σ) * Real.exp (-(x ^ 2 / 2)) *
            (hermiteMonic (m + 1)).eval x : ℝ) : ℂ) := by
          push_cast; field_simp [show (σ : ℂ) ≠ 0 by exact_mod_cast hσ.ne']
      _ = ((Real.sqrt (2 * Real.pi) * σ ^ (-((m + 1 : ℕ) : ℤ) - 1) * Real.exp (-(x ^ 2 / 2)) *
            (hermiteMonic (m + 1)).eval x : ℝ) : ℂ) := by rw [hpow]

private lemma strictPairs_prod_eq_vandermonde (k : ℕ) (v : Fin k → ℂ) :
    ∏ q ∈ strictPairs k, (v q.1 - v q.2) =
      (-1 : ℂ) ^ (k * (k - 1) / 2) * (Matrix.vandermonde v).det := by
  have hflip : ∏ q ∈ strictPairs k, (v q.1 - v q.2) =
      (-1 : ℂ) ^ (strictPairs k).card * ∏ q ∈ strictPairs k, (v q.2 - v q.1) := by
    calc ∏ q ∈ strictPairs k, (v q.1 - v q.2)
        = ∏ q ∈ strictPairs k, ((-1 : ℂ) * (v q.2 - v q.1)) :=
          Finset.prod_congr rfl fun _ _ => by ring
      _ = (-1 : ℂ) ^ (strictPairs k).card * ∏ q ∈ strictPairs k, (v q.2 - v q.1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hset_eq : (Finset.univ.filter fun q : Fin k × Fin k => q.1 < q.2) =
      Finset.univ.biUnion fun i : Fin k => (Finset.Ioi i).map
        ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map, Finset.mem_Ioi, Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact ⟨a, b, h, rfl⟩
    · rintro ⟨a', b', h, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact h
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k)) fun i : Fin k =>
      (Finset.Ioi i).map ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, h⟩ := hp2
    exact hij (Prod.mk.inj h).1.symm
  have hcard : (strictPairs k).card = k * (k - 1) / 2 := by
    clear v hflip
    have hbij : (strictPairs k).card = ∑ i : Fin k, (Finset.Ioi i).card := by
      dsimp only [strictPairs]
      rw [hset_eq, Finset.card_biUnion (fun i _ j _ hij =>
        hdisj (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij)]
      refine Finset.sum_congr rfl fun i _ => Finset.card_map _
    rw [hbij]
    have hsum : ∑ i : Fin k, (Finset.Ioi i).card = ∑ i : Fin k, (k - 1 - i.val) :=
      Finset.sum_congr rfl fun i _ => by simp [Fin.card_Ioi]
    rw [hsum, Fin.sum_univ_eq_sum_range]
    clear hset_eq hdisj hbij hsum
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      have : ∑ i ∈ Finset.range k, (k + 1 - 1 - (i + 1)) = ∑ i ∈ Finset.range k, (k - 1 - i) :=
        Finset.sum_congr rfl fun i _ => by omega
      rw [this, ih]
      cases k with
      | zero => simp
      | succ m =>
        have h1 : (m + 1) * (m + 1 - 1) = (m + 1) * m := rfl
        have h2 : (m + 1 + 1) * (m + 1 + 1 - 1) = (m + 1) * m + 2 * (m + 1) := by
          simp only [Nat.add_sub_cancel]; ring
        rw [h1, h2, Nat.add_mul_div_left _ _ two_pos]; omega
  have hprod : ∏ q ∈ strictPairs k, (v q.2 - v q.1) = (Matrix.vandermonde v).det := by
    rw [Matrix.det_vandermonde]
    dsimp only [strictPairs]
    rw [hset_eq, Finset.prod_biUnion (fun i _ j _ hij =>
      hdisj (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_map]; rfl
  rw [hflip, hcard, hprod]

private lemma part7 (k : ℕ) (σ : ℝ) (x : Fin k → ℝ) (hk : 1 ≤ k) (hσ : 0 < σ) :
    gaussianVandermondeIntegral k σ x =
      (((2 * Real.pi) ^ (-(k : ℝ) / 2) *
        σ ^ (-((k * (k + 1) / 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
      (∏ i : Fin k, Complex.exp (-((x i : ℂ) ^ 2 / 2))) *
      (∏ q ∈ strictPairs k, ((x q.1 : ℂ) - (x q.2 : ℂ))) := by
  dsimp only [gaussianVandermondeIntegral]
  rw [integral_div]
  have hvan : ∀ t : Fin k → ℝ,
      ∏ q ∈ strictPairs k, (Complex.I * ((t q.1 : ℂ) - (t q.2 : ℂ))) =
        (-1 : ℂ) ^ (k * (k - 1) / 2) *
          ∑ τ : Equiv.Perm (Fin k),
            (Equiv.Perm.sign τ : ℂ) * ∏ i : Fin k, (Complex.I * (t i : ℂ)) ^ (τ i).val := by
    intro t
    have h1 : ∏ q ∈ strictPairs k, (Complex.I * ((t q.1 : ℂ) - (t q.2 : ℂ))) =
        ∏ q ∈ strictPairs k, ((Complex.I * (t q.1 : ℂ)) - (Complex.I * (t q.2 : ℂ))) :=
      Finset.prod_congr rfl fun _ _ => by ring
    rw [h1, strictPairs_prod_eq_vandermonde k (fun i => Complex.I * (t i : ℂ)),
      ← Matrix.det_transpose, Matrix.det_apply]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp [Matrix.vandermonde_apply, Units.smul_def, zsmul_eq_mul]
  have hrew : (fun t : Fin k → ℝ =>
      Complex.exp (∑ i : Fin k, (-(σ : ℂ) * (x i : ℂ) * (Complex.I * (t i : ℂ)) +
          (σ : ℂ) ^ 2 * (Complex.I * (t i : ℂ)) ^ 2 / 2)) *
        ∏ q ∈ strictPairs k, (Complex.I * ((t q.1 : ℂ) - (t q.2 : ℂ)))) =
      fun t : Fin k → ℝ =>
        (-1 : ℂ) ^ (k * (k - 1) / 2) *
          ∑ τ : Equiv.Perm (Fin k),
            (Equiv.Perm.sign τ : ℂ) *
              ∏ i : Fin k,
                (Complex.I * (t i : ℂ)) ^ (τ i).val *
                Complex.exp (-(σ : ℂ) * (x i : ℂ) * (Complex.I * (t i : ℂ)) -
                  (σ : ℂ) ^ 2 * (t i : ℂ) ^ 2 / 2) := by
    funext t
    rw [hvan t, Complex.exp_sum]
    have hterm : ∀ i : Fin k,
        Complex.exp (-(σ : ℂ) * (x i : ℂ) * (Complex.I * (t i : ℂ)) +
          (σ : ℂ) ^ 2 * (Complex.I * (t i : ℂ)) ^ 2 / 2) =
        Complex.exp (-(σ : ℂ) * (x i : ℂ) * (Complex.I * (t i : ℂ)) -
          (σ : ℂ) ^ 2 * (t i : ℂ) ^ 2 / 2) := fun i => by
      congr 1; rw [mul_pow, Complex.I_sq]; ring
    simp_rw [hterm]
    rw [← mul_assoc, mul_comm (∏ i, _) ((-1 : ℂ) ^ _), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => by
      rw [Finset.prod_mul_distrib]; ring
  rw [hrew, integral_const_mul]
  have hint_prod : ∀ τ : Equiv.Perm (Fin k),
      Integrable (fun t : Fin k → ℝ => ∏ i : Fin k,
        (Complex.I * (t i : ℂ)) ^ (τ i).val *
          Complex.exp (-(σ : ℂ) * (x i : ℂ) * (Complex.I * (t i : ℂ)) -
            (σ : ℂ) ^ 2 * (t i : ℂ) ^ 2 / 2)) volume := fun τ => by
    exact Integrable.fintype_prod (μ := fun _ : Fin k => (volume : Measure ℝ))
      (fun i => integrable_pow_mul_gauss σ (x i) hσ (τ i).val)
  rw [integral_finset_sum _ (fun τ _ => (hint_prod τ).const_mul _)]
  have hsum_eq : ∑ τ : Equiv.Perm (Fin k),
      ∫ t : Fin k → ℝ, (Equiv.Perm.sign τ : ℂ) *
        ∏ i : Fin k,
          (Complex.I * (t i : ℂ)) ^ (τ i).val *
          Complex.exp (-(σ : ℂ) * (x i : ℂ) * (Complex.I * (t i : ℂ)) -
            (σ : ℂ) ^ 2 * (t i : ℂ) ^ 2 / 2) =
      ((Real.sqrt (2 * Real.pi) ^ k *
        σ ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) : ℝ) : ℂ) *
      (∏ i : Fin k, Complex.exp (-((x i : ℂ) ^ 2 / 2))) *
      (Matrix.of (fun i j : Fin k => (((Polynomial.eval (x i) (hermiteMonic j.val)) : ℝ) : ℂ))).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp_rw [Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_const_mul]
    have hprod_int := integral_fintype_prod_eq_prod (μ := fun _ : Fin k => (volume : Measure ℝ))
      (f := fun i : Fin k => fun t : ℝ =>
        (Complex.I * (t : ℂ)) ^ (τ i).val *
          Complex.exp (-(σ : ℂ) * (x i : ℂ) * (Complex.I * (t : ℂ)) -
            (σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
    change (Equiv.Perm.sign τ : ℂ) * ∫ t : Fin k → ℝ, _ ∂(Measure.pi fun _ => volume) = _
    rw [hprod_int]
    simp_rw [gaussian_moment_eq σ hσ _ _]
    have hσ_sum : ∑ i : Fin k, (-((τ i).val : ℤ) - 1) = -((k * (k + 1) / 2 : ℕ) : ℤ) := by
      rw [Equiv.sum_comp τ (fun j : Fin k => -((j.val : ℤ)) - 1)]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => -((i : ℤ)) - 1)]
      have h : ∑ i ∈ Finset.range k, (-(i : ℤ) - 1) = -(∑ i ∈ Finset.range k, ((i : ℤ) + 1)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h]; congr 1
      have htri : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((i : ℤ) + 1) = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have hstep : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
          rw [hstep, Nat.add_mul_div_left _ _ two_pos]; push_cast; ring
      exact htri k
    have hprod_fact : ∏ i : Fin k,
        ((Real.sqrt (2 * Real.pi) * σ ^ (-((τ i).val : ℤ) - 1) * Real.exp (-(x i ^ 2 / 2)) *
          Polynomial.eval (x i) (hermiteMonic (τ i).val) : ℝ) : ℂ) =
        ((Real.sqrt (2 * Real.pi) ^ k * σ ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) : ℝ) : ℂ) *
        (∏ i : Fin k, Complex.exp (-((x i : ℂ) ^ 2 / 2))) *
        ∏ i : Fin k, (((Polynomial.eval (x i) (hermiteMonic (τ i).val)) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_zpow]
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hσp : ∏ i : Fin k, (σ : ℂ) ^ (-((τ i).val : ℤ) - 1) =
          (σ : ℂ) ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) := by
        have hpz : ∀ (s : Finset (Fin k)),
            ∏ i ∈ s, (σ : ℂ) ^ (-((τ i).val : ℤ) - 1) =
            (σ : ℂ) ^ (∑ i ∈ s, (-((τ i).val : ℤ) - 1)) := by
          intro s; induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.sum_cons, ih,
              zpow_add₀ (show (σ : ℂ) ≠ 0 by exact_mod_cast hσ.ne')]
        rw [hpz Finset.univ, hσ_sum]
      rw [hσp]
      have hexp_p : ∏ i : Fin k, ((Real.exp (-(x i ^ 2 / 2)) : ℝ) : ℂ) =
          ∏ i : Fin k, Complex.exp (-((x i : ℂ) ^ 2 / 2)) :=
        Finset.prod_congr rfl fun i _ => by
          rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
      rw [hexp_p]
    rw [hprod_fact]
    rw [Units.smul_def, zsmul_eq_mul]; ring
  rw [hsum_eq]
  have hdet_eq : (Matrix.of (fun i j : Fin k => (((Polynomial.eval (x i) (hermiteMonic j.val)) : ℝ) : ℂ))).det =
      (Matrix.vandermonde (fun i : Fin k => (x i : ℂ))).det := by
    let pC : Fin k → Polynomial ℂ := fun j => (hermiteMonic j.val).map (algebraMap ℝ ℂ)
    have hdeg : ∀ j : Fin k, (pC j).natDegree = j.val := fun j => by
      dsimp only [pC]
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective,
        (hermiteMonic_deg_monic j.val).1]
    have hmon : ∀ j : Fin k, (pC j).Monic := fun j =>
      (hermiteMonic_deg_monic j.val).2.map _
    have h := (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i : Fin k => (x i : ℂ)) pC hdeg hmon).symm
    have hmat : Matrix.of (fun i j : Fin k => (pC j).eval (x i : ℂ)) =
        Matrix.of (fun i j : Fin k => (((Polynomial.eval (x i) (hermiteMonic j.val)) : ℝ) : ℂ)) := by
      ext i j; dsimp only [Matrix.of_apply, pC]
      rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ (hermiteMonic j.val) (RingHom.id ℝ) (algebraMap ℝ ℂ) (x i)).symm
    rwa [hmat] at h
  rw [hdet_eq]
  have hcomb : (-1 : ℂ) ^ (k * (k - 1) / 2) * (Matrix.vandermonde (fun i : Fin k => (x i : ℂ))).det =
      ∏ q ∈ strictPairs k, ((x q.1 : ℂ) - (x q.2 : ℂ)) :=
    (strictPairs_prod_eq_vandermonde k (fun i => (x i : ℂ))).symm
  have hpref : Real.sqrt (2 * Real.pi) ^ k / (2 * Real.pi) ^ k =
      (2 * Real.pi) ^ (-(k : ℝ) / 2) := by
    have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) k,
      ← Real.rpow_mul h2p.le, ← Real.rpow_natCast (2 * Real.pi) k,
      ← Real.rpow_sub h2p]
    congr 1; ring
  have hσ_r : σ ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) = σ ^ (-((k * (k + 1) / 2 : ℕ) : ℝ)) := by
    rw [← Real.rpow_intCast]; congr 1; push_cast; rfl
  rw [hσ_r]
  calc (-1 : ℂ) ^ (k * (k - 1) / 2) *
        (((Real.sqrt (2 * Real.pi) ^ k * σ ^ (-((k * (k + 1) / 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (∏ i : Fin k, Complex.exp (-((x i : ℂ) ^ 2 / 2))) *
          (Matrix.vandermonde (fun i : Fin k => (x i : ℂ))).det) /
        ((2 * Real.pi : ℝ) : ℂ) ^ k
      = (((Real.sqrt (2 * Real.pi) ^ k / (2 * Real.pi) ^ k) *
            σ ^ (-((k * (k + 1) / 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
        (∏ i : Fin k, Complex.exp (-((x i : ℂ) ^ 2 / 2))) *
        ((-1 : ℂ) ^ (k * (k - 1) / 2) * (Matrix.vandermonde (fun i : Fin k => (x i : ℂ))).det) := by
        push_cast; field_simp [show ((2 * Real.pi : ℝ) : ℂ) ≠ 0 by exact_mod_cast (show (2 * Real.pi) ≠ 0 by positivity)]
    _ = (((2 * Real.pi) ^ (-(k : ℝ) / 2) * σ ^ (-((k * (k + 1) / 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
        (∏ i : Fin k, Complex.exp (-((x i : ℂ) ^ 2 / 2))) *
        (∏ q ∈ strictPairs k, ((x q.1 : ℂ) - (x q.2 : ℂ))) := by
        rw [hpref, hcomb]

private lemma part7_refute :
    gaussianVandermondeIntegral 1 2 (fun _ => 0) ≠
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) *
        (2 : ℝ) ^ (-((1 * (1 + 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
      (∏ i : Fin 1, Complex.exp (-(((0 : ℝ) : ℂ) ^ 2 / 2))) *
      (∏ q ∈ strictPairs 1, (((0 : ℝ) : ℂ) - ((0 : ℝ) : ℂ))) := by
  rw [part7 1 2 (fun _ => 0) le_rfl (by norm_num)]
  have hempty : strictPairs 1 = ∅ := by
    ext ⟨a, b⟩; simp [strictPairs, Fin.lt_def]
  rw [hempty]
  simp only [Finset.prod_empty, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    neg_zero, Complex.exp_zero, pow_one]
  intro heq
  have hr : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (-((1 * (1 + 1) / 2 : ℕ) : ℝ)) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (-((1 * (1 + 1) : ℕ) : ℝ)) := by
    have := congrArg Complex.re heq
    simp only [Finset.card_empty, pow_zero, mul_one, Nat.cast_one,
      ← Complex.ofReal_mul, Complex.ofReal_re] at this
    exact this
  have hpos : 0 < (2 * Real.pi) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hne : (2 : ℝ) ^ (-((1 * (1 + 1) / 2 : ℕ) : ℝ)) ≠ (2 : ℝ) ^ (-((1 * (1 + 1) : ℕ) : ℝ)) := by
    norm_num
  exact hne (mul_left_cancel₀ hpos.ne' hr)

/-! ### Part 8: Proposition `uniconv` -/

private lemma mem_interlacingSet_iff {n : ℕ} (μ : PartN n) (l : PartN (n + 1)) :
    μ ∈ interlacingSet l ↔ Interlaces μ l := by
  dsimp only [interlacingSet]
  rw [Finset.mem_filterMap]
  constructor
  · rintro ⟨⟨f, hf⟩, _, hsome⟩
    split_ifs at hsome with hanti
    · have hμ : ⟨f, hanti⟩ = μ := Option.some.inj hsome
      subst hμ
      intro i
      have hi := (Fintype.mem_piFinset.mp hf) i
      exact Finset.mem_Icc.mp hi
  · intro hinter
    have hf_mem : μ.val ∈ Fintype.piFinset fun i : Fin n => Finset.Icc (l.val i.succ) (l.val i.castSucc) :=
      Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (hinter i)
    exact ⟨⟨μ.val, hf_mem⟩, Finset.mem_attach _ _, by simp [μ.property]⟩

private lemma interlacingSet_nonempty {n : ℕ} (l : PartN (n + 1)) :
    (interlacingSet l).Nonempty := by
  let μ : PartN n := ⟨fun i => l.val i.castSucc, fun i j hij => l.property (Fin.castSucc_le_castSucc_iff.mpr hij)⟩
  refine ⟨μ, (mem_interlacingSet_iff μ l).mpr fun i => ⟨l.property (Fin.castSucc_le_succ i), le_rfl⟩⟩

private lemma partWeight_le_of_interlaces {n : ℕ} {μ : PartN n} {l : PartN (n + 1)}
    (h : Interlaces μ l) : partWeight μ ≤ partWeight l := by
  dsimp only [partWeight]
  calc ∑ i : Fin n, μ.val i ≤ ∑ i : Fin n, l.val i.castSucc :=
        Finset.sum_le_sum fun i _ => (h i).2
    _ ≤ ∑ i : Fin (n + 1), l.val i := by
        rw [Fin.sum_univ_castSucc]; exact Nat.le_add_right _ _

private lemma skewRowCount_le {n : ℕ} (μ : PartN n) (l : PartN (n + 1)) :
    skewRowCount μ l ≤ n := by
  dsimp only [skewRowCount]
  calc (Finset.univ.filter fun i : Fin n => l.val i.succ < μ.val i).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

private noncomputable def dimN : ∀ {n : ℕ}, PartN n → ℕ
  | 0, _ => 1
  | _ + 1, l => ∑ μ ∈ interlacingSet l, dimN μ

private lemma dimN_pos {n : ℕ} (l : PartN n) : 0 < dimN l := by
  induction n with
  | zero => exact one_pos
  | succ n ih =>
    dsimp only [dimN]
    obtain ⟨μ₀, hμ₀⟩ := interlacingSet_nonempty l
    exact Finset.sum_pos' (fun μ _ => (ih μ).le) ⟨μ₀, hμ₀, ih μ₀⟩

private lemma stableG_one_real (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∀ {n : ℕ} (l : PartN n),
      (stableG p l (fun _ => 1)).im = 0 ∧
      ((1 - p) ^ (n * n) * (dimN l : ℝ) ≤ (stableG p l (fun _ => 1)).re) := by
  intro n l
  induction n with
  | zero => simp [stableG, dimN]
  | succ n ih =>
    dsimp only [stableG, dimN]
    have h1p0 : 0 < 1 - p := by linarith
    have h1p1 : 1 - p ≤ 1 := by linarith
    have him : (∑ μ ∈ interlacingSet l,
        skewG p μ l 1 * stableG p μ (fun _ => 1)).im = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun μ hμ => ?_
      have hi := (mem_interlacingSet_iff μ l).mp hμ
      have hsk : skewG p μ l 1 = (((1 - p) ^ skewRowCount μ l : ℝ) : ℂ) := by
        simp [skewG, hi]
      rw [hsk, Complex.mul_im, Complex.ofReal_im, zero_mul, (ih μ).1, mul_zero, add_zero]
    have hre : (1 - p) ^ ((n + 1) * (n + 1)) * (∑ μ ∈ interlacingSet l, (dimN μ : ℝ)) ≤
        (∑ μ ∈ interlacingSet l, skewG p μ l 1 * stableG p μ (fun _ => 1)).re := by
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun μ hμ => ?_
      have hi := (mem_interlacingSet_iff μ l).mp hμ
      have hsk : skewG p μ l 1 = (((1 - p) ^ skewRowCount μ l : ℝ) : ℂ) := by
        simp [skewG, hi]
      rw [hsk, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hpow_le : (1 - p) ^ (n + 1) ≤ (1 - p) ^ skewRowCount μ l :=
        pow_le_pow_of_le_one h1p0.le h1p1 (le_trans (skewRowCount_le μ l) (Nat.le_succ n))
      have hsq_le : (1 - p) ^ ((n + 1) * (n + 1)) ≤ (1 - p) ^ (n + 1) * (1 - p) ^ (n * n) := by
        rw [← pow_add]
        exact pow_le_pow_of_le_one h1p0.le h1p1 (by nlinarith)
      calc (1 - p) ^ ((n + 1) * (n + 1)) * (dimN μ : ℝ)
          ≤ ((1 - p) ^ (n + 1) * (1 - p) ^ (n * n)) * (dimN μ : ℝ) :=
            mul_le_mul_of_nonneg_right hsq_le (Nat.cast_nonneg _)
        _ = (1 - p) ^ (n + 1) * ((1 - p) ^ (n * n) * (dimN μ : ℝ)) := by ring
        _ ≤ (1 - p) ^ skewRowCount μ l * (stableG p μ (fun _ => 1)).re :=
            mul_le_mul hpow_le (ih μ).2 (by positivity) (by positivity)
    exact ⟨him, by simpa [Nat.cast_sum] using hre⟩

private lemma stableG_norm_le (p r : ℝ) (hp0 : 0 ≤ p) (hr0 : 0 < r) :
    ∀ {n : ℕ} (l : PartN n) (z : Fin n → ℂ), (∀ i, ‖z i‖ ≤ r) →
      ‖stableG p l z‖ ≤ r ^ partWeight l * (1 + p * r) ^ (n * n) * (dimN l : ℝ) := by
  intro n l z hz
  induction n with
  | zero => simp [stableG, partWeight, dimN]
  | succ n ih =>
    dsimp only [stableG, dimN]
    rw [Nat.cast_sum, Finset.mul_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun μ hμ => ?_)
    have hi := (mem_interlacingSet_iff μ l).mp hμ
    have hw_le := partWeight_le_of_interlaces hi
    rw [norm_mul]
    have hsk_le : ‖skewG p μ l (z (Fin.last n))‖ ≤
        r ^ (partWeight l - partWeight μ) * (1 + p * r) ^ (n + 1) := by
      dsimp only [skewG]
      rw [if_pos hi, norm_mul, norm_pow, norm_pow]
      have h1 : ‖z (Fin.last n)‖ ^ (partWeight l - partWeight μ) ≤
          r ^ (partWeight l - partWeight μ) :=
        pow_le_pow_left₀ (norm_nonneg _) (hz (Fin.last n)) _
      have h2 : ‖(1 : ℂ) - (p : ℂ) * z (Fin.last n)‖ ≤ 1 + p * r := by
        calc ‖(1 : ℂ) - (p : ℂ) * z (Fin.last n)‖
            ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) * z (Fin.last n)‖ := norm_sub_le _ _
          _ = 1 + p * ‖z (Fin.last n)‖ := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0]
          _ ≤ 1 + p * r := by linarith [mul_le_mul_of_nonneg_left (hz (Fin.last n)) hp0]
      have h3 : ‖(1 : ℂ) - (p : ℂ) * z (Fin.last n)‖ ^ skewRowCount μ l ≤ (1 + p * r) ^ (n + 1) :=
        le_trans (pow_le_pow_left₀ (norm_nonneg _) h2 _)
          (pow_le_pow_right₀ (by nlinarith) (le_trans (skewRowCount_le μ l) (Nat.le_succ n)))
      exact mul_le_mul h1 h3 (by positivity) (by positivity)
    have htail := ih μ (fun i => z i.castSucc) (fun i => hz i.castSucc)
    have hpow_r : r ^ (partWeight l - partWeight μ) * r ^ partWeight μ = r ^ partWeight l := by
      rw [← pow_add, Nat.sub_add_cancel hw_le]
    have hpow_p : (1 + p * r) ^ (n + 1) * (1 + p * r) ^ (n * n) ≤
        (1 + p * r) ^ ((n + 1) * (n + 1)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by nlinarith) (by nlinarith)
    calc ‖skewG p μ l (z (Fin.last n))‖ * ‖stableG p μ (fun i => z i.castSucc)‖
        ≤ (r ^ (partWeight l - partWeight μ) * (1 + p * r) ^ (n + 1)) *
            (r ^ partWeight μ * (1 + p * r) ^ (n * n) * (dimN μ : ℝ)) :=
          mul_le_mul hsk_le htail (norm_nonneg _) (by positivity)
      _ = r ^ partWeight l * ((1 + p * r) ^ (n + 1) * (1 + p * r) ^ (n * n)) * (dimN μ : ℝ) := by
          rw [← hpow_r]; ring
      _ ≤ r ^ partWeight l * (1 + p * r) ^ ((n + 1) * (n + 1)) * (dimN μ : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_p (by positivity)) (Nat.cast_nonneg _)

private def partDiffEquiv (n : ℕ) : PartN n ≃ (Fin n → ℕ) where
  toFun l j :=
    if h : j.val + 1 < n then l.val j - l.val ⟨j.val + 1, h⟩ else l.val j
  invFun d :=
    ⟨fun i => ∑ j : Fin n, if i ≤ j then d j else 0, by
      intro i₁ i₂ hle
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (le_trans hle h1) h2
      · exact Nat.zero_le _
      · exact le_rfl⟩
  left_inv l := by
    apply Subtype.ext; funext i
    dsimp only
    have htel : ∀ k : ℕ, (hk : i.val + k ≤ n) →
        ∑ j : Fin n, (if i.val ≤ j.val ∧ j.val < i.val + k then
            (if h : j.val + 1 < n then l.val j - l.val ⟨j.val + 1, h⟩ else l.val j) else 0) =
        l.val i - (if h : i.val + k < n then l.val ⟨i.val + k, h⟩ else 0) := by
      intro k hk
      induction k with
      | zero =>
        simp only [add_zero, lt_self_iff_false, and_false, ↓reduceIte, Finset.sum_const_zero]
        have hi : i.val < n := i.isLt
        rw [dif_pos hi]; simp
      | succ k ih =>
        have hstep : (Finset.univ.filter fun j : Fin n => i.val ≤ j.val ∧ j.val < i.val + (k + 1)) =
            insert ⟨i.val + k, by omega⟩ (Finset.univ.filter fun j : Fin n => i.val ≤ j.val ∧ j.val < i.val + k) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnotmem : (⟨i.val + k, by omega⟩ : Fin n) ∉
            Finset.univ.filter fun j : Fin n => i.val ≤ j.val ∧ j.val < i.val + k := by
          simp
        rw [← Finset.sum_filter, hstep, Finset.sum_insert hnotmem, Finset.sum_filter, ih (by omega)]
        rw [dif_pos (by omega : i.val + k < n)]
        have hle1 : l.val ⟨i.val + k, by omega⟩ ≤ l.val i :=
          l.property (Fin.mk_le_mk.mpr (by omega))
        split_ifs with hnext hnext2
        · have hle2 : l.val ⟨i.val + k + 1, hnext⟩ ≤ l.val ⟨i.val + k, by omega⟩ :=
            l.property (Fin.mk_le_mk.mpr (by omega))
          have heq : (⟨i.val + (k + 1), hnext2⟩ : Fin n) = ⟨i.val + k + 1, hnext⟩ := by
            ext; dsimp; omega
          rw [heq, add_comm]
          exact Nat.sub_add_sub_cancel hle1 hle2
        · exact absurd (by omega) hnext2
        · exact absurd (by omega) hnext
        · omega
    have hfull := htel (n - i.val) (by omega)
    have hsum_eq : ∑ j : Fin n, (if i ≤ j then
        (if h : j.val + 1 < n then l.val j - l.val ⟨j.val + 1, h⟩ else l.val j) else 0) =
        ∑ j : Fin n, (if i.val ≤ j.val ∧ j.val < i.val + (n - i.val) then
          (if h : j.val + 1 < n then l.val j - l.val ⟨j.val + 1, h⟩ else l.val j) else 0) :=
      Finset.sum_congr rfl fun j _ =>
        if_congr ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩ rfl rfl
    rw [hsum_eq, hfull, dif_neg (by omega)]; omega
  right_inv d := by
    funext j
    dsimp only
    split_ifs with h
    · have hsub : ∑ k : Fin n, (if j ≤ k then d k else 0) -
          ∑ k : Fin n, (if (⟨j.val + 1, h⟩ : Fin n) ≤ k then d k else 0) = d j := by
        have heq : ∑ k : Fin n, (if j ≤ k then d k else 0) =
            d j + ∑ k : Fin n, (if (⟨j.val + 1, h⟩ : Fin n) ≤ k then d k else 0) := by
          have h1 : (Finset.univ.filter fun k : Fin n => j ≤ k) =
              insert j (Finset.univ.filter fun k : Fin n => (⟨j.val + 1, h⟩ : Fin n) ≤ k) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.le_def, Fin.ext_iff]; omega
          have hnm : j ∉ Finset.univ.filter fun k : Fin n => (⟨j.val + 1, h⟩ : Fin n) ≤ k := by
            simp [Fin.le_def]
          rw [← Finset.sum_filter, h1, Finset.sum_insert hnm, Finset.sum_filter]
        omega
      exact hsub
    · have hlast : (Finset.univ.filter fun k : Fin n => j ≤ k) = {j} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]; omega
      rw [← Finset.sum_filter, hlast, Finset.sum_singleton]

private lemma partWeight_partDiffEquiv_symm {n : ℕ} (d : Fin n → ℕ) :
    partWeight ((partDiffEquiv n).symm d) = ∑ j : Fin n, (j.val + 1) * d j := by
  dsimp only [partWeight, partDiffEquiv, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter fun i : Fin n => i ≤ j).card = j.val + 1 := by
    have : (Finset.univ.filter fun i : Fin n => i ≤ j) = Finset.Iic j := by
      ext i; simp
    rw [this, Fin.card_Iic]
  exact hcard

private lemma tsum_prod_geom (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    Summable (fun d : Fin n → ℕ => ∏ j : Fin n, (r ^ (j.val + 1)) ^ (d j)) ∧
    (∑' d : Fin n → ℕ, ∏ j : Fin n, (r ^ (j.val + 1)) ^ (d j) =
      ∏ j : Fin n, (1 - r ^ (j.val + 1))⁻¹) := by
  have hgen : ∀ (m : ℕ) (w : Fin m → ℝ), (∀ j, 0 ≤ w j ∧ w j < 1) →
      Summable (fun d : Fin m → ℕ => ∏ j : Fin m, w j ^ (d j)) ∧
      (∑' d : Fin m → ℕ, ∏ j : Fin m, w j ^ (d j) = ∏ j : Fin m, (1 - w j)⁻¹) := by
    intro m
    induction m with
    | zero => intro w _; exact ⟨(hasSum_unique _).summable, by simp⟩
    | succ m ihm =>
      intro w hw
      have hhd : Summable (fun k : ℕ => w 0 ^ k) := summable_geometric_of_lt_one (hw 0).1 (hw 0).2
      have htl := ihm (fun j => w j.succ) (fun j => hw j.succ)
      have hprod_s : Summable (fun p : ℕ × (Fin m → ℕ) => w 0 ^ p.1 * ∏ j : Fin m, w j.succ ^ (p.2 j)) :=
        summable_prod_of_nonneg
          (f := fun k : ℕ => w 0 ^ k)
          (g := fun d : Fin m → ℕ => ∏ j : Fin m, w j.succ ^ (d j))
          (fun k => pow_nonneg (hw 0).1 k)
          (fun d => Finset.prod_nonneg fun (j : Fin m) _ => pow_nonneg (hw j.succ).1 (d j))
          hhd htl.1
      let eqv : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) := Fin.consEquiv (fun _ => ℕ)
      have hterm : (fun d : Fin (m + 1) → ℕ => ∏ j : Fin (m + 1), w j ^ (d j)) ∘ eqv =
          fun p : ℕ × (Fin m → ℕ) => w 0 ^ p.1 * ∏ j : Fin m, w j.succ ^ (p.2 j) := by
        funext p; simp [eqv, Fin.prod_univ_succ]
      have hsum_m : Summable (fun d : Fin (m + 1) → ℕ => ∏ j : Fin (m + 1), w j ^ (d j)) :=
        (eqv.summable_iff (f := fun d : Fin (m + 1) → ℕ => ∏ j : Fin (m + 1), w j ^ (d j))).mp
          (by rw [hterm]; exact hprod_s)
      refine ⟨hsum_m, ?_⟩
      rw [← eqv.tsum_eq]
      change ∑' p : ℕ × (Fin m → ℕ), ((fun d : Fin (m + 1) → ℕ => ∏ j : Fin (m + 1), w j ^ (d j)) ∘ eqv) p = _
      rw [hterm, ← hhd.tsum_mul_tsum htl.1 hprod_s,
        tsum_geometric_of_lt_one (hw 0).1 (hw 0).2, htl.2, Fin.prod_univ_succ]
  exact hgen n (fun j => r ^ (j.val + 1))
    (fun j => ⟨pow_nonneg hr0.le _, pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero j.val)⟩)

private lemma part8 (p : ℝ) (n : ℕ) (r : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ l : PartN n, 0 < (stableG p l (fun _ => 1)).re ∧ (stableG p l (fun _ => 1)).im = 0) ∧
    (∀ (l : PartN n) (z : Fin n → ℂ), (∀ i, ‖z i‖ ≤ r) →
      ‖stableG p l z / stableG p l (fun _ => 1)‖ ≤
        r ^ partWeight l * ((1 + p * r) / (1 - p)) ^ (n * n)) ∧
    Summable (fun l : PartN n => r ^ partWeight l) ∧
    (∑' l : PartN n, r ^ partWeight l = ∏ i : Fin n, (1 - r ^ (i.val + 1))⁻¹) ∧
    (∀ (c : PartN n → ℂ) (z : Fin n → ℂ), (∀ l, ‖c l‖ ≤ 1) → (∀ i, ‖z i‖ ≤ r) →
      Summable (fun l : PartN n => c l * (stableG p l z / stableG p l (fun _ => 1)))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ F : Finset (PartN n),
      ∀ (c : PartN n → ℂ) (z : Fin n → ℂ) (G : Finset (PartN n)),
        (∀ l, ‖c l‖ ≤ 1) → (∀ i, ‖z i‖ ≤ r) → F ⊆ G →
        ‖(∑' l : PartN n, c l * (stableG p l z / stableG p l (fun _ => 1))) -
          ∑ l ∈ G, c l * (stableG p l z / stableG p l (fun _ => 1))‖ < ε) := by
  have h1p0 : 0 < 1 - p := by linarith
  have hpos_im : ∀ l : PartN n, 0 < (stableG p l (fun _ => 1)).re ∧ (stableG p l (fun _ => 1)).im = 0 := by
    intro l
    obtain ⟨him, hlb⟩ := stableG_one_real p hp0 hp1 l
    have hd : (0 : ℝ) < (dimN l : ℝ) := by exact_mod_cast dimN_pos l
    exact ⟨lt_of_lt_of_le (mul_pos (pow_pos h1p0 _) hd) hlb, him⟩
  have hratio_bd : ∀ (l : PartN n) (z : Fin n → ℂ), (∀ i, ‖z i‖ ≤ r) →
      ‖stableG p l z / stableG p l (fun _ => 1)‖ ≤
        r ^ partWeight l * ((1 + p * r) / (1 - p)) ^ (n * n) := by
    intro l z hz
    rw [norm_div]
    have hnum := stableG_norm_le p r hp0 hr0 l z hz
    have hden_lb := (stableG_one_real p hp0 hp1 l).2
    have hden_norm : (1 - p) ^ (n * n) * (dimN l : ℝ) ≤ ‖stableG p l (fun _ => 1)‖ := by
      have hre_eq : ‖stableG p l (fun _ => 1)‖ = (stableG p l (fun _ => 1)).re := by
        have hc : stableG p l (fun _ => 1) = (((stableG p l (fun _ => 1)).re : ℝ) : ℂ) :=
          Complex.ext rfl (by simp [(hpos_im l).2])
        conv_lhs => rw [hc]
        rw [Complex.norm_real, Real.norm_of_nonneg (hpos_im l).1.le]
      rw [hre_eq]; exact hden_lb
    have hd_pos : (0 : ℝ) < (dimN l : ℝ) := by exact_mod_cast dimN_pos l
    have hlb_pos : 0 < (1 - p) ^ (n * n) * (dimN l : ℝ) := mul_pos (pow_pos h1p0 _) hd_pos
    calc ‖stableG p l z‖ / ‖stableG p l (fun _ => 1)‖
        ≤ (r ^ partWeight l * (1 + p * r) ^ (n * n) * (dimN l : ℝ)) /
            ((1 - p) ^ (n * n) * (dimN l : ℝ)) :=
          div_le_div₀ (by positivity) hnum hlb_pos hden_norm
      _ = r ^ partWeight l * ((1 + p * r) / (1 - p)) ^ (n * n) := by
          rw [div_pow]; field_simp [hd_pos.ne', (pow_pos h1p0 _).ne']
  obtain ⟨hpg_sum, hpg_eq⟩ := tsum_prod_geom r hr0 hr1 n
  have hwt_eq : (fun l : PartN n => r ^ partWeight l) ∘ (partDiffEquiv n).symm =
      fun d : Fin n → ℕ => ∏ j : Fin n, (r ^ (j.val + 1)) ^ (d j) := by
    funext d
    change r ^ partWeight ((partDiffEquiv n).symm d) = _
    rw [partWeight_partDiffEquiv_symm]
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => by rw [pow_mul]
  have hr_sum : Summable (fun l : PartN n => r ^ partWeight l) :=
    ((partDiffEquiv n).symm.summable_iff).mp (hwt_eq.symm ▸ hpg_sum)
  have hr_tsum : ∑' l : PartN n, r ^ partWeight l = ∏ i : Fin n, (1 - r ^ (i.val + 1))⁻¹ := by
    rw [← (partDiffEquiv n).symm.tsum_eq]
    change ∑' d : Fin n → ℕ, ((fun l : PartN n => r ^ partWeight l) ∘ (partDiffEquiv n).symm) d = _
    rw [hwt_eq, hpg_eq]
  let C : ℝ := ((1 + p * r) / (1 - p)) ^ (n * n)
  let M : PartN n → ℝ := fun l => r ^ partWeight l * C
  have hM_nn : ∀ l, 0 ≤ M l := fun l => mul_nonneg (pow_nonneg hr0.le _) (by positivity)
  have hM_sum : Summable M := hr_sum.mul_right C
  have hterm_bd : ∀ (c : PartN n → ℂ) (z : Fin n → ℂ), (∀ l, ‖c l‖ ≤ 1) → (∀ i, ‖z i‖ ≤ r) →
      ∀ l, ‖c l * (stableG p l z / stableG p l (fun _ => 1))‖ ≤ M l := fun c z hc hz l => by
    rw [norm_mul]
    calc ‖c l‖ * ‖stableG p l z / stableG p l (fun _ => 1)‖
        ≤ 1 * M l := mul_le_mul (hc l) (hratio_bd l z hz) (norm_nonneg _) zero_le_one
      _ = M l := one_mul _
  have hsumm : ∀ (c : PartN n → ℂ) (z : Fin n → ℂ), (∀ l, ‖c l‖ ≤ 1) → (∀ i, ‖z i‖ ≤ r) →
      Summable (fun l : PartN n => c l * (stableG p l z / stableG p l (fun _ => 1))) :=
    fun c z hc hz => Summable.of_norm_bounded hM_sum (hterm_bd c z hc hz)
  have hunif : ∀ ε : ℝ, 0 < ε → ∃ F : Finset (PartN n),
      ∀ (c : PartN n → ℂ) (z : Fin n → ℂ) (G : Finset (PartN n)),
        (∀ l, ‖c l‖ ≤ 1) → (∀ i, ‖z i‖ ≤ r) → F ⊆ G →
        ‖(∑' l : PartN n, c l * (stableG p l z / stableG p l (fun _ => 1))) -
          ∑ l ∈ G, c l * (stableG p l z / stableG p l (fun _ => 1))‖ < ε := by
    intro ε hε
    have ht := Metric.tendsto_atTop.mp hM_sum.hasSum ε hε
    obtain ⟨F, hF⟩ := ht
    refine ⟨F, fun c z G hc hz hFG => ?_⟩
    have hg_sum := hsumm c z hc hz
    have htail_eq : (∑' l : PartN n, c l * (stableG p l z / stableG p l (fun _ => 1))) -
        ∑ l ∈ G, c l * (stableG p l z / stableG p l (fun _ => 1)) =
        ∑' l : { l : PartN n // l ∉ G }, c l.val * (stableG p l.val z / stableG p l.val (fun _ => 1)) := by
      have h := hg_sum.sum_add_tsum_compl (s := G)
      exact sub_eq_of_eq_add' h.symm
    have hM_tail_eq : (∑' l : PartN n, M l) - ∑ l ∈ G, M l =
        ∑' l : { l : PartN n // l ∉ G }, M l.val := by
      have h := hM_sum.sum_add_tsum_compl (s := G)
      exact sub_eq_of_eq_add' h.symm
    rw [htail_eq]
    have hsub_M : Summable (fun l : { l : PartN n // l ∉ G } => M l.val) :=
      hM_sum.subtype _
    calc ‖∑' l : { l : PartN n // l ∉ G }, c l.val * (stableG p l.val z / stableG p l.val (fun _ => 1))‖
        ≤ ∑' l : { l : PartN n // l ∉ G }, ‖c l.val * (stableG p l.val z / stableG p l.val (fun _ => 1))‖ :=
          norm_tsum_le_tsum_norm (hg_sum.subtype _).norm
      _ ≤ ∑' l : { l : PartN n // l ∉ G }, M l.val :=
          (hg_sum.subtype _).norm.tsum_le_tsum (fun l => hterm_bd c z hc hz l.val) hsub_M
      _ = (∑' l : PartN n, M l) - ∑ l ∈ G, M l := hM_tail_eq.symm
      _ < ε := by
          have hd := hF G hFG
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hM_sum.sum_le_tsum G fun l _ => hM_nn l))] at hd
          linarith
  exact ⟨hpos_im, hratio_bd, hr_sum, hr_tsum, hsumm, hunif⟩

end OMA_P_2510_23430_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_23430_c2.main :=
  ⟨OMA_P_2510_23430_c2.part1,
   OMA_P_2510_23430_c2.part2,
   OMA_P_2510_23430_c2.part3,
   OMA_P_2510_23430_c2.part4_real,
   OMA_P_2510_23430_c2.part4_complex,
   OMA_P_2510_23430_c2.part5,
   OMA_P_2510_23430_c2.part6_real,
   OMA_P_2510_23430_c2.part6_complex,
   OMA_P_2510_23430_c2.part7,
   OMA_P_2510_23430_c2.part7_refute,
   OMA_P_2510_23430_c2.part8⟩
