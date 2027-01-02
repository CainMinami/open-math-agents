import OMAStatements.S_mo_226309_c2

open Filter Topology Finset OMA.S_mo_226309_c2

namespace DyadicTails

variable {a : ℝ}

private lemma root_spec (ha : 0 < a) (hu : a < 1) :
    0 < base a 0 ∧ base a 0 < 1 / 2 ∧ (1 + a) * base a 0 = a := by
  simp only [base, pow_zero, pow_one]
  exact ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < 1 + a)).2 (by linarith),
    mul_div_cancel₀ _ (by positivity)⟩

private lemma step (a : ℝ) (k : ℕ) : base a (k + 1) = base a k ^ 2 := by
  simp only [base, pow_succ (2 : ℕ), pow_mul]

private lemma bounds (ha : 0 < a) (hu : a < 1) (k : ℕ) :
    0 < base a k ∧ base a k ≤ base a 0 := by
  obtain ⟨hp, hr, _⟩ := root_spec ha hu
  induction k with
  | zero => exact ⟨hp, le_rfl⟩
  | succ k ih =>
    rw [step]
    exact ⟨sq_pos_of_pos ih.1, by nlinarith [ih.1, ih.2]⟩

private lemma factor (ha : 0 < a) (hu : a < 1) (k : ℕ) :
    (1 + a) * base a (k + 1) - a < 0 ∧
    |base a (k + 1) / ((1 + a) * base a (k + 1) - a)| ≤ base a 0 := by
  obtain ⟨hp, hr, he⟩ := root_spec ha hu
  obtain ⟨hx, hx'⟩ := bounds ha hu k
  have hz := (bounds ha hu (k + 1)).1
  have h : (1 + a) * base a (k + 1) ≤ a * base a 0 := by
    calc
      _ ≤ (1 + a) * base a 0 ^ 2 := by
        rw [step]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by rw [sq, ← mul_assoc, he]
  have hn : (1 + a) * base a (k + 1) - a < 0 := by nlinarith
  refine ⟨hn, ?_⟩
  rw [abs_div, abs_of_pos hz, abs_of_neg hn, div_le_iff₀ (neg_pos.mpr hn)]
  linarith [congrArg (fun x : ℝ => x * base a (k + 1)) he]

private lemma coeff_bound (ha : 0 < a) (hu : a < 1) (k : ℕ) :
    |coeff a k| ≤ base a 0 ^ k := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    unfold coeff at *
    rw [prod_range_succ, abs_mul, pow_succ]
    exact mul_le_mul ih (factor ha hu k).2 (abs_nonneg _) (pow_nonneg (root_spec ha hu).1.le _)

private lemma bound (ha : 0 < a) (hu : a < 1) (j k : ℕ) :
    ‖coeff a k * base a k ^ j‖ ≤ base a 0 ^ k * base a 0 ^ j := by
  obtain ⟨hx, hy⟩ := bounds ha hu k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx.le _)]
  exact mul_le_mul (coeff_bound ha hu k) (pow_le_pow_left₀ hx.le hy _)
    (by positivity) (pow_nonneg (root_spec ha hu).1.le _)

private lemma sums (ha : 0 < a) (hu : a < 1) (j : ℕ) :
    HasSum (fun k => coeff a k * base a k ^ j) (series a j) := by
  obtain ⟨hp, hr, _⟩ := root_spec ha hu
  exact (Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hp.le (by linarith)).mul_right (base a 0 ^ j))
      (bound ha hu j)).hasSum

private lemma decay (ha : 0 < a) (hu : a < 1) :
    Tendsto (series a) atTop (𝓝 0) := by
  obtain ⟨hp, hr, _⟩ := root_spec ha hu
  have h1 : base a 0 < 1 := by linarith
  have hg := hasSum_geometric_of_lt_one hp.le h1
  refine squeeze_zero_norm (fun j =>
    (sums ha hu j).norm_le_of_bounded (hg.mul_right (base a 0 ^ j)) (bound ha hu j)) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le h1).const_mul ((1 - base a 0)⁻¹)

private lemma initial (ha : 0 < a) (hu : a < 1) : 0 < series a 0 := by
  obtain ⟨hp, hr, _⟩ := root_spec ha hu
  have h1 : base a 0 < 1 := by linarith
  have hg := (hasSum_nat_add_iff' 1).2 (hasSum_geometric_of_lt_one hp.le h1)
  have hs := (hasSum_nat_add_iff' 1).2 (sums ha hu 0)
  have h := hs.norm_le_of_bounded hg (fun k => by simpa using bound ha hu 0 (k + 1))
  have h0 : coeff a 0 = 1 := by simp [coeff]
  simp only [sum_range_one, pow_zero, h0, mul_one, Real.norm_eq_abs] at h
  have hi : (1 - base a 0)⁻¹ < 2 := by
    rw [inv_eq_one_div, div_lt_iff₀ (by linarith : 0 < 1 - base a 0)]
    linarith
  linarith [(abs_le.mp h).1]

private def Law (a : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ j, (1 + a) * F (j + 1) - a * F j = F (2 * j + 2)

-- 首项被消去，余项逐项变成下标加倍后的级数。
private lemma law_series (ha : 0 < a) (hu : a < 1) : Law a (series a) := by
  intro j
  have hh := ((sums ha hu (j + 1)).mul_left (1 + a)).sub ((sums ha hu j).mul_left a)
  have hs := (hasSum_nat_add_iff' 1).2 hh
  have hz : (1 + a) * (coeff a 0 * base a 0 ^ (j + 1)) -
      a * (coeff a 0 * base a 0 ^ j) = 0 := by
    rw [pow_succ]
    linear_combination (coeff a 0 * base a 0 ^ j) * (root_spec ha hu).2.2
  rw [sum_range_one, hz, sub_zero] at hs
  refine HasSum.unique ?_ (sums ha hu (2 * j + 2))
  refine hs.congr_fun ?_
  intro k
  have hc : coeff a (k + 1) * ((1 + a) * base a (k + 1) - a) =
      coeff a k * base a (k + 1) := by
    unfold coeff
    rw [prod_range_succ, mul_assoc, div_mul_cancel₀ _ (factor ha hu k).1.ne]
  rw [show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul, ← step, pow_succ]
  linear_combination -(base a (k + 1) ^ j) * hc

-- 在趋零的尾和上，正的最大值只能由左端点控制。
private lemma maximum {F : ℕ → ℝ} (ha : 0 < a) (hl : Law a F)
    (ht : Tendsto F atTop (𝓝 0)) {b : ℝ} (hb : 0 ≤ b)
    {m : ℕ} (hm : F m ≤ b) {n : ℕ} (hn : m ≤ n) : F n ≤ b := by
  by_contra! bad
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (hb.trans_lt bad)))
  obtain ⟨k, hk, hmax⟩ := exists_max_image (Icc m (N + n)) F
    ⟨n, mem_Icc.mpr ⟨hn, by omega⟩⟩
  have hn' := hmax n (mem_Icc.mpr ⟨hn, by omega⟩)
  have top : ∀ i, m ≤ i → F i ≤ F k := by
    intro i hi
    by_cases hiN : i ≤ N + n
    · exact hmax i (mem_Icc.mpr ⟨hi, hiN⟩)
    · exact (hN i (by omega)).le.trans hn'
  have strict : ∀ i, m ≤ i → F i < F k := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact (hm.trans_lt bad).trans_le hn'
    | succ i hi ih =>
      have hmul := mul_lt_mul_of_pos_left ih ha
      have he := hl i
      apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 1 + a)
      linarith [top (2 * i + 2) (by omega)]
  exact (strict k (mem_Icc.mp hk).1).false

private lemma nonneg_series (ha : 0 < a) (hu : a < 1) (j : ℕ) : 0 ≤ series a j := by
  have hl : Law a (fun n => -series a n) := by
    intro n
    dsimp
    linarith [law_series ha hu n]
  have ht : Tendsto (fun n => -series a n) atTop (𝓝 0) := by
    simpa using (decay ha hu).neg
  exact neg_nonpos.mp (maximum ha hl ht le_rfl (neg_nonpos.mpr (initial ha hu).le) (Nat.zero_le j))

private lemma denom (ha : 0 < a) (hu : a < 1) : 0 < series a 1 := by
  have he := law_series ha hu 0
  norm_num at he
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 1 + a)
  linarith [nonneg_series ha hu 2, mul_pos ha (initial ha hu)]

private lemma telescoping {F P : ℕ → ℝ} (hd : ∀ j, P j = F j - F (j + 1)) (j : ℕ) :
    ∑ i ∈ Ico (j + 1) (2 * j + 2), P i = F (j + 1) - F (2 * j + 2) := by
  rw [sum_Ico_eq_sub P (by omega)]
  simp only [hd, sum_range_sub']
  ring

private lemma construct (ha : 0 < a) (hu : a < 1) : IsSolution a (closedForm a) := by
  have hp := denom ha hu
  have hl := law_series ha hu
  have ht := decay ha hu
  have hn : ∀ j, 0 ≤ closedForm a j := fun j =>
    div_nonneg (sub_nonneg.mpr (maximum ha hl ht (nonneg_series ha hu j) le_rfl
      (Nat.le_succ j))) hp.le
  let F := fun n => series a n / series a 1
  have hd : ∀ j, closedForm a j = F j - F (j + 1) := fun j => sub_div _ _ _
  refine ⟨hn, ?_, ?_⟩
  · rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => hn (i + 1))]
    have ht' : Tendsto (fun i => F (i + 1)) atTop (𝓝 0) := by
      simpa [F, Function.comp_def] using ((ht.comp (tendsto_add_atTop_nat 1)).div_const (series a 1))
    have hs : ∀ n, ∑ i ∈ range n, closedForm a (i + 1) = 1 - F (n + 1) := by
      intro n
      simp only [hd]
      rw [sum_range_sub' (fun i => F (i + 1))]
      simp [F, hp.ne']
    simp only [hs]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht'
  · intro j
    rw [telescoping hd, hd]
    dsimp [F]
    linear_combination -(1 / series a 1) * hl j

private lemma compare {F G : ℕ → ℝ} (ha : 0 < a)
    (hf : Law a F) (hg : Law a G) (tf : Tendsto F atTop (𝓝 0))
    (tg : Tendsto G atTop (𝓝 0)) (he : F 1 = G 1) {j : ℕ} (hj : 1 ≤ j) : F j ≤ G j := by
  have hl : Law a (fun i => F i - G i) := by
    intro i
    dsimp
    linarith [hf i, hg i]
  have ht : Tendsto (fun i => F i - G i) atTop (𝓝 0) := by simpa using tf.sub tg
  exact sub_nonpos.mp (maximum ha hl ht le_rfl (sub_nonpos.mpr he.le) hj)

private lemma unique {P Q : ℕ → ℝ} (ha : 0 < a)
    (hp : IsSolution a P) (hq : IsSolution a Q) : P = Q := by
  let T := fun (R : ℕ → ℝ) (j : ℕ) => (1 + R 0) - ∑ i ∈ range j, R i
  have h1 : ∀ R, T R 1 = 1 := by intro R; simp [T]
  have hd : ∀ R j, R j = T R j - T R (j + 1) := by
    intro R j
    simp only [T, sum_range_succ]
    ring
  have spec : ∀ R, IsSolution a R → Law a (T R) ∧ Tendsto (T R) atTop (𝓝 0) := by
    intro R hR
    constructor
    · intro j
      have he := hR.2.2 j
      rw [telescoping (hd R), hd R j] at he
      linarith
    · have hs : HasSum R (1 + R 0) := by
        simpa only [sum_range_one] using (hasSum_nat_add_iff (f := R) 1).1 hR.2.1
      simpa only [sub_self] using (tendsto_const_nhds (x := 1 + R 0)).sub hs.tendsto_sum_nat
  obtain ⟨lp, tp⟩ := spec P hp
  obtain ⟨lq, tq⟩ := spec Q hq
  have he := (h1 P).trans (h1 Q).symm
  have eq : ∀ j, 1 ≤ j → T P j = T Q j := fun _ hj =>
    le_antisymm (compare ha lp lq tp tq he hj) (compare ha lq lp tq tp he.symm hj)
  have allEq : T P = T Q := by
    funext j
    cases j with
    | zero =>
      have e := lp 0
      have f := lq 0
      norm_num at e f
      rw [he, eq 2 (by decide)] at e
      apply mul_left_cancel₀ ha.ne'
      linarith
    | succ j => exact eq _ (by omega)
  funext j
  rw [hd P j, hd Q j, allEq]

private lemma necessary {P : ℕ → ℝ} (h : IsSolution a P) : 0 < a := by
  by_contra! hn
  have hz : (fun j : ℕ => P (j + 1)) = fun _ => 0 := by
    funext j
    apply le_antisymm _ (h.1 _)
    calc
      P (j + 1) ≤ ∑ i ∈ Ico (j + 1) (2 * j + 2), P i :=
        single_le_sum (f := P) (fun i _ => h.1 i) (mem_Ico.mpr ⟨le_rfl, by omega⟩)
      _ = a * P j := (h.2.2 j).symm
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn (h.1 _)
  have hs := h.2.1
  rw [hz] at hs
  exact one_ne_zero (hs.unique hasSum_zero)

theorem classification : type_of% @OMA.S_mo_226309_c2.main := by
  intro a hu
  refine ⟨fun ha => ⟨fun j => (sums ha hu j).summable, denom ha hu⟩, ?_⟩
  intro P
  constructor
  · intro h
    have ha := necessary h
    exact ⟨ha, unique ha h (construct ha hu)⟩
  · rintro ⟨ha, rfl⟩
    exact construct ha hu

end DyadicTails

theorem OMA.solution : type_of% @OMA.S_mo_226309_c2.main :=
  DyadicTails.classification
