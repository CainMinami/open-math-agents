import OMAStatements.S_oeis_a397443_c2

open OMA.S_oeis_a397443_c2 Filter Real Finset
open scoped Topology
noncomputable section
namespace InverseCount

def li (c x : ℝ) := ∫ t in c..x, (log t)⁻¹

variable {c x y : ℝ}

lemma li_deriv (hc : 1 < c) (hx : c ≤ x) :
    HasDerivAt (li c) (log x)⁻¹ x := by
  have H : ∀ t ∈ Set.Ioi (1 : ℝ), ContinuousAt (fun u => (log u)⁻¹) t :=
    fun t ht => (differentiableOn_inv_log.differentiableAt
      (isOpen_Ioi.mem_nhds ht)).continuousAt
  have hi : ContinuousOn (fun t => (log t)⁻¹) (Set.uIcc c x) := by
    rw [Set.uIcc_of_le hx]
    exact fun t ht => (H t (hc.trans_le ht.1)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi H x (hc.trans_le hx))
    (H x (hc.trans_le hx))

lemma li_bound (hc : 1 < c) (hx : c ≤ x) (hy : x ≤ y) :
    |li c y - li c x| ≤ (log x)⁻¹ * (y - x) := by
  rcases hy.eq_or_lt with rfl | h
  · simp
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (li c) (fun t => (log t)⁻¹) h
    (fun z hz => (li_deriv hc (hx.trans hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => li_deriv hc (hx.trans hz.1.le))
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he, abs_mul,
    abs_of_pos (sub_pos.mpr h), abs_of_pos (inv_pos.mpr (log_pos ((hc.trans_le hx).trans ht.1)))]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (log_pos (hc.trans_le hx)) (log_le_log (by linarith) ht.1.le))
    (sub_nonneg.mpr h.le)

def term (c x : ℝ) (m : ℕ) :=
  (ArithmeticFunction.moebius m : ℝ) / m * li c (max c (x ^ (m : ℝ)⁻¹))

lemma active (hc : 1 < c) (hx : 1 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    m ≤ ⌊log x / log c⌋₊ ↔ c ≤ x ^ (m : ℝ)⁻¹ := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hxp : 0 < x := by linarith
  rw [Nat.le_floor_iff (div_nonneg (log_nonneg hx) (log_pos hc).le),
    le_div_iff₀ (log_pos hc), ← log_le_log_iff (by linarith : 0 < c) (by positivity),
    log_rpow hxp, ← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]

lemma count_pad (hc : 1 < c) (hx : 1 ≤ x) {M : ℕ}
    (hM : ⌊log x / log c⌋₊ ≤ M) (h1 : 1 ≤ M) :
    count c x = li c (max c x) + ∑ m ∈ Icc 2 M, term c x m := by
  calc
    count c x = ∑ m ∈ Icc 1 ⌊log x / log c⌋₊, term c x m := by
      apply sum_congr rfl
      intro m hm
      obtain ⟨h, h'⟩ := mem_Icc.mp hm
      rw [term, max_eq_right ((active hc hx h).mp h')]
      rfl
    _ = ∑ m ∈ Icc 1 M, term c x m := by
      apply sum_subset (fun m h => mem_Icc.mpr ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2.trans hM⟩)
      intro m hm hn
      have h := (mem_Icc.mp hm).1
      have hl : x ^ (m : ℝ)⁻¹ < c := lt_of_not_ge fun hh =>
        hn (mem_Icc.mpr ⟨h, (active hc hx h).mpr hh⟩)
      rw [term, max_eq_left hl.le]
      simp [li]
    _ = _ := by
      have he : Icc 1 M = insert 1 (Icc 2 M) := by
        ext i
        simp only [mem_Icc, mem_insert]
        omega
      rw [he, sum_insert (by simp)]
      simp [term]

lemma root_diff (hx : 1 ≤ x) (hy : x ≤ y) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    max c (y ^ p) - max c (x ^ p) ≤ √y * ((y - x) / y) := by
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := by linarith
  have h := self_le_rpow_of_le_one (div_nonneg hxp.le hyp.le)
    ((div_le_one hyp).mpr hy) (show p ≤ 1 by linarith)
  rw [div_rpow hxp.le hyp.le, le_div_iff₀ (by positivity)] at h
  calc
    _ ≤ y ^ p - x ^ p := by
      have := rpow_le_rpow hxp.le hy hp
      rcases le_total c (y ^ p) with H | H
      · rw [max_eq_right H]
        exact sub_le_sub_left (le_max_right _ _) _
      · rw [max_eq_left H]
        exact (sub_nonpos.mpr (le_max_left _ _)).trans (sub_nonneg.mpr this)
    _ ≤ y ^ p * ((y - x) / y) := by
      rw [sub_div, div_self hyp.ne']
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [sqrt_eq_rpow]
                                            exact rpow_le_rpow_of_exponent_le (hx.trans hy) hp')
      (div_nonneg (sub_nonneg.mpr hy) hyp.le)

lemma term_diff (hc : 1 < c) (hx : 1 ≤ x) (hy : x ≤ y) {m : ℕ} (hm : 2 ≤ m) :
    |term c y m - term c x m| ≤ (log c)⁻¹ * (√y * ((y - x) / y)) := by
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by linarith
  have hmu : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
  have hs : |(ArithmeticFunction.moebius m : ℝ) / m| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith
  have hl : c ≤ max c (x ^ (m : ℝ)⁻¹) := le_max_left _ _
  have hu := max_le_max_left c (rpow_le_rpow (by linarith : 0 ≤ x) hy (inv_pos.mpr hp).le)
  have he : (m : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hmr
  rw [term, term, ← mul_sub, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hs).trans ((li_bound hc hl hu).trans ?_)
  exact mul_le_mul (inv_anti₀ (log_pos hc) (log_le_log (by linarith) hl))
    (root_diff hx hy (inv_pos.mpr hp).le he) (sub_nonneg.mpr hu) (inv_pos.mpr (log_pos hc)).le

/- 把两个和补零到相同的上限。取 x = 1 可估计余项本身，取 y = x + 1 可估计单步增量。 -/
def tail (c x : ℝ) := count c x - li c (max c x)
def rate (c y : ℝ) := log y / √y / (log c) ^ 2

lemma tail_diff (hc : 1 < c) (hx : 1 ≤ x) (hxy : x ≤ y) (hy : c ≤ y) :
    |tail c y - tail c x| ≤ rate c y * (y - x) := by
  have hl := log_pos hc
  have hyl := log_pos (hc.trans_le hy)
  have hyp : 0 < y := by linarith
  let M := ⌊log y / log c⌋₊
  have h1 : 1 ≤ M := by
    apply (Nat.le_floor_iff (div_nonneg hyl.le hl.le)).mpr
    rw [Nat.cast_one, le_div_iff₀ hl, one_mul]
    exact log_le_log (by linarith) hy
  have hm : ⌊log x / log c⌋₊ ≤ M :=
    Nat.floor_mono (div_le_div_of_nonneg_right (log_le_log (by linarith) hxy) hl.le)
  have hcard : ((Icc 2 M).card : ℝ) ≤ log y / log c := by
    refine le_trans ?_ (Nat.floor_le (div_nonneg hyl.le hl.le))
    rw [Nat.card_Icc]
    exact_mod_cast (show M + 1 - 2 ≤ M by omega)
  rw [tail, tail, count_pad hc (hx.trans hxy) le_rfl h1, count_pad hc hx hm h1,
    add_sub_cancel_left, add_sub_cancel_left, ← sum_sub_distrib]
  let B := (log c)⁻¹ * (√y * ((y - x) / y))
  have hb : 0 ≤ B := by
    have := sub_nonneg.mpr hxy
    unfold B
    positivity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ (Icc 2 M).card • B :=
      sum_le_card_nsmul _ _ _ fun m h => term_diff hc hx hxy (mem_Icc.mp h).1
    _ ≤ (log y / log c) * B := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hb
    _ = _ := by
      have hs := Real.sqrt_pos.2 hyp
      unfold B rate
      field_simp
      ring_nf
      rw [Real.sq_sqrt hyp.le]
      ring

lemma pow_log_sqrt (k : ℕ) :
    Tendsto (fun x : ℝ => log x ^ k / √x) atTop (𝓝 0) := by
  simpa only [sqrt_eq_rpow, Real.rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop (k : ℝ) (show (0 : ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero

lemma rate_zero (c : ℝ) : Tendsto (rate c) atTop (𝓝 0) := by
  unfold rate
  simpa using (pow_log_sqrt 1).div_const (log c ^ 2)

lemma step (hc : 1 < c) :
    ∀ᶠ k : ℕ in atTop, count c ↑(k+1) - count c k < 1 := by
  have h : Tendsto (fun x : ℝ => (log x)⁻¹ + rate c (x+1)) atTop (𝓝 0) := by
    simpa using tendsto_log_atTop.inv_tendsto_atTop.add
      ((rate_zero c).comp (tendsto_atTop_add_const_right atTop 1 tendsto_id))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop c).and (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))))]
    with k hk
  obtain ⟨hx, hb⟩ := hk
  have hy : (k : ℝ) ≤ k + 1 := by linarith
  have h₁ := (le_abs_self _).trans (tail_diff hc (hc.le.trans hx) hy (hx.trans hy))
  have h₂ := (le_abs_self _).trans (li_bound hc hx hy)
  rw [tail, tail, max_eq_right (hx.trans hy), max_eq_right hx] at h₁
  push_cast
  linarith

lemma tail_limit (hc : 1 < c) :
    Tendsto (fun x => (count c x - li c x) * (log x ^ 3 / x)) atTop (𝓝 0) := by
  have hz : tail c 1 = 0 := by
    simp [tail, count, max_eq_left hc.le, li]
  have h : Tendsto (fun x => rate c x * log x ^ 3) atTop (𝓝 0) := by
    have H := (pow_log_sqrt 4).div_const (log c ^ 2)
    rw [zero_div] at H
    apply H.congr'
    filter_upwards with x
    unfold rate
    ring
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop c] with x hx
  have hx' := hc.trans_le hx
  have hp : 0 < x := by linarith
  have hl := log_pos hx'
  have H := tail_diff hc le_rfl hx'.le hx
  rw [hz, sub_zero, tail, max_eq_right hx] at H
  simp only [Function.comp_apply, abs_mul, abs_of_pos (by positivity : 0 < log x ^ 3 / x)]
  refine (mul_le_mul_of_nonneg_right H (by positivity : 0 ≤ log x ^ 3 / x)).trans ?_
  have hr : 0 ≤ rate c x := by unfold rate; positivity
  calc
    _ ≤ rate c x * x * (log x ^ 3 / x) := by gcongr; linarith
    _ = _ := by field_simp

/- 对数积分减去前三项后，余项的导数恰为 6 / (log x)⁴。 -/
def q (k : ℕ) (x : ℝ) := x / log x ^ k
def residual (c x : ℝ) := li c x - (q 1 x + q 2 x + 2 * q 3 x)

lemma dq (k : ℕ) (hx : 1 < x) :
    HasDerivAt (q (k+1)) (1 / log x ^ (k+1) - (↑k + 1) / log x ^ (k+2)) x := by
  have hp : 0 < x := by linarith
  have hl := log_pos hx
  have hd := (hasDerivAt_id' x).div ((Real.hasDerivAt_log hp.ne').pow (k+1))
    (by change log x ^ (k+1) ≠ 0; positivity)
  convert hd using 1 <;> try rfl
  simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [show k + 2 = k + 1 + 1 from rfl, pow_succ, pow_succ]
  field_simp
  ring

lemma dresidual (hc : 1 < c) (hx : c ≤ x) :
    HasDerivAt (residual c) (6 / log x ^ 4) x := by
  have h := hc.trans_le hx
  have hl := log_pos h
  have hd := (li_deriv hc hx).sub (((dq 0 h).add (dq 1 h)).add ((dq 2 h).const_mul 2))
  convert hd using 1 <;> try rfl
  norm_num
  ring

lemma lower_bound {f f' : ℝ → ℝ}
    (h : ∀ᶠ x in atTop, HasDerivAt f (f' x) x ∧ 0 ≤ f' x) :
    ∃ b : ℝ, ∀ᶠ x in atTop, b ≤ f x := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  refine ⟨f a, ?_⟩
  filter_upwards [eventually_gt_atTop a] with x hx
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f f' hx
    (fun t ht => (ha t ht.1).1.continuousAt.continuousWithinAt)
    (fun t ht => (ha t ht.1.le).1)
  exact sub_nonneg.mp ((eq_div_iff (sub_pos.mpr hx).ne').mp he ▸
    mul_nonneg (ha z hz.1.le).2 (sub_nonneg.mpr hx.le) : 0 ≤ f x - f a)

lemma residual_limit (hc : 1 < c) :
    Tendsto (fun x => residual c x * (log x ^ 3 / x)) atTop (𝓝 0) := by
  obtain ⟨a, ha⟩ := lower_bound (f := residual c) (f' := fun x => 6 / log x ^ 4) (by
    filter_upwards [eventually_ge_atTop c] with x hx
    exact ⟨dresidual hc hx, by positivity⟩)
  obtain ⟨b, hb⟩ := lower_bound (f := fun x => 12 * q 4 x - residual c x)
    (f' := fun x => 12 * (1 / log x ^ 4 - 4 / log x ^ 5) - 6 / log x ^ 4) (by
      filter_upwards [eventually_ge_atTop c, tendsto_log_atTop.eventually (eventually_ge_atTop 8)]
        with x hx hl
      refine ⟨?_, ?_⟩
      · have H := ((dq 3 (hc.trans_le hx)).const_mul 12).sub (dresidual hc hx)
        norm_num at H ⊢
        exact H
      · have hl' := log_pos (hc.trans_le hx)
        field_simp
        linarith)
  have ht : Tendsto (fun x : ℝ => log x ^ 3 / x) atTop (𝓝 0) :=
    isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero
  have h₁ := ht.const_mul a
  rw [mul_zero] at h₁
  have h₂ := (tendsto_log_atTop.inv_tendsto_atTop.const_mul 12).sub (ht.const_mul b)
  rw [mul_zero, mul_zero, sub_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [ha, eventually_gt_atTop (1 : ℝ)] with x hx hx'
    have := log_pos hx'
    have : 0 < x := by linarith
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  · filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with x hx hx'
    have hl := log_pos hx'
    have hp : 0 < x := by linarith
    calc
      _ ≤ (12 * q 4 x - b) * (log x ^ 3 / x) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by unfold q; rw [Pi.inv_apply]; field_simp

def scaled (x y : ℝ) := (y * log x / x - 1 - 1 / log x) * log x ^ 2

lemma count_limit (hc : 1 < c) :
    Tendsto (fun x => scaled x (count c x)) atTop (𝓝 2) := by
  have h := ((tail_limit hc).add (residual_limit hc)).add_const 2
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hl := log_pos hx
  have hp : 0 < x := by linarith
  unfold scaled residual q
  field_simp
  ring

lemma first_term {ι : Type} {l : Filter ι} {u v : ι → ℝ} (hu : Tendsto u l atTop)
    (h : Tendsto (fun i => scaled (u i) (v i)) l (𝓝 2)) :
    Tendsto (fun i => v i * log (u i) / u i) l (𝓝 1) := by
  have hl := tendsto_log_atTop.comp hu
  have H := ((h.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hl)).add
    hl.inv_tendsto_atTop).add_const 1
  norm_num at H
  apply H.congr'
  filter_upwards [hu.eventually (eventually_gt_atTop 1)] with i hi
  have hp := log_pos hi
  unfold scaled
  simp only [mul_div_cancel_right₀ _ (by positivity : log (u i) ^ 2 ≠ 0)]
  ring

lemma count_top (hc : 1 < c) : Tendsto (count c) atTop atTop := by
  have h : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℝ => log x / x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (log_pos hx) (by linarith)
  have H := (first_term tendsto_id (count_limit hc)).pos_mul_atTop one_pos
    h'.inv_tendsto_nhdsGT_zero
  apply H.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hl := log_pos hx
  have hp : 0 < x := by linarith
  simp only [id_eq, Pi.inv_apply]
  field_simp

lemma index_top {f : ℕ → ℝ} {g : ℕ → ℕ} (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ f (g n)) :
    Tendsto g atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  obtain ⟨b, hb⟩ := ((Set.finite_Iic m).image f).bddAbove
  filter_upwards [h, tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop b)]
    with n hn hn'
  by_contra! hm
  exact hn'.not_ge (hn.trans (hb ⟨g n, hm.le, rfl⟩))

lemma floor_iff (z : ℝ) (n : ℕ) :
    ⌊z⌋ = (n : ℤ) ↔ (n : ℝ) ≤ z ∧ z < n + 1 := by
  rw [Int.floor_eq_iff, Int.cast_natCast]

/- 首次达到 n 时，前一步的值小于 n，且增量最终小于 1。因此无需假设截断和单调。 -/
lemma least_eventually (hc : 1 < c) :
    ∀ᶠ n : ℕ in atTop, IsLeast {k : ℕ | 2 ≤ k ∧ ⌊count c k⌋ = (n : ℤ)} (source c n) := by
  let s := fun n : ℕ => {k : ℕ | 2 ≤ k ∧ (n : ℝ) ≤ count c k}
  let g := fun n => sInf (s n)
  have hne (n : ℕ) : (s n).Nonempty := by
    exact ((eventually_ge_atTop 2).and
      (((count_top hc).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (n : ℝ)))).exists
  have hg (n : ℕ) : (n : ℝ) ≤ count c (g n) := (Nat.sInf_mem (hne n)).2
  have ht : Tendsto g atTop atTop :=
    index_top (f := fun k => count c k) (.of_forall hg)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (step hc)
  filter_upwards [ht.eventually (eventually_ge_atTop (K + 3))] with n hn
  change K + 3 ≤ g n at hn
  have hlt : count c ↑(g n - 1) < (n : ℝ) := by
    by_contra! h
    have : g n ≤ g n - 1 := Nat.sInf_le (s := s n) ⟨by omega, h⟩
    omega
  have h := hK (g n - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ g n)] at h
  apply isLeast_csInf
  exact ⟨g n, by omega, (floor_iff _ _).mpr ⟨hg n, by linarith⟩⟩

def a (c : ℝ) (n : ℕ) : ℝ := source c n

lemma brackets (hc : 1 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ count c (a c n) ∧ count c (a c n) < n + 1 := by
  filter_upwards [least_eventually hc] with n hn
  exact (floor_iff _ _).mp hn.1.2

lemma a_top (hc : 1 < c) : Tendsto (a c) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (index_top (f := fun k => count c k) (g := source c) ((brackets hc).mono fun _ h => h.1))

lemma at_source (hc : 1 < c) :
    Tendsto (fun n : ℕ => scaled (a c n) n) atTop (𝓝 2) := by
  have ht := a_top hc
  have h₁ := (count_limit hc).comp ht
  have h₂ : Tendsto (fun n => log (a c n) ^ 3 / a c n) atTop (𝓝 0) :=
    isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h := h₁.sub h₂
  rw [sub_zero] at h
  have he : ∀ᶠ n : ℕ in atTop,
      scaled (a c n) (count c (a c n)) - log (a c n) ^ 3 / a c n ≤ scaled (a c n) n ∧
      scaled (a c n) n ≤ scaled (a c n) (count c (a c n)) := by
    filter_upwards [brackets hc, ht.eventually (eventually_gt_atTop 1)] with n hn hx
    have hl := log_pos hx
    have hp : 0 < a c n := by linarith
    have hn' := hn.1
    unfold scaled
    constructor
    · have e := mul_le_mul_of_nonneg_right hn.2.le
        (by positivity : 0 ≤ log (a c n) ^ 3 / a c n)
      simp only [div_eq_mul_inv] at e ⊢
      linarith only [e]
    · gcongr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h h₁
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

/- 令 x = a(n)，b = x/n。先用计数函数的展开得到 (b - log x + 1) b → -1。 -/
def b (c : ℝ) (n : ℕ) := a c n / n

lemma b_top (hc : 1 < c) : Tendsto (b c) atTop atTop := by
  have ht := a_top hc
  have h := first_term ht (at_source hc)
  have H := (tendsto_log_atTop.comp ht).atTop_mul_pos
    (inv_pos.mpr one_pos) (h.inv₀ one_ne_zero)
  apply H.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 1), eventually_gt_atTop 0] with n hx hn
  have hl := log_pos hx
  have hp : 0 < a c n := by linarith
  simp only [Function.comp_apply, b]
  field_simp

lemma invert_count (hc : 1 < c) :
    Tendsto (fun n => (b c n - log n - log (b c n) + 1) * b c n) atTop (𝓝 (-1)) := by
  have ht := a_top hc
  have hs := at_source hc
  have h := first_term ht hs
  have H := (((hs.div_atTop (tendsto_log_atTop.comp ht)).add_const 1).sub hs).div
    (h.pow 2) (by norm_num)
  norm_num at H
  apply H.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 1), eventually_gt_atTop 0] with n hx hn
  have hl := log_pos hx
  have hp : 0 < a c n := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold b scaled
  rw [Pi.div_apply, log_div hp.ne' hn'.ne']
  field_simp
  ring

lemma log_correction {u v : ℕ → ℝ} (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (hs : Tendsto (fun n => (u n - v n) ^ 2 / u n) atTop (𝓝 0)) :
    Tendsto (fun n => log (u n / v n) * v n - (u n - v n)) atTop (𝓝 0) := by
  have h := hs.neg
  rw [neg_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [hu.eventually (eventually_gt_atTop 0),
      hv.eventually (eventually_gt_atTop 0)] with n hn hm
    have H := mul_le_mul_of_nonneg_right
      (one_sub_inv_le_log_of_pos (div_pos hn hm)) hm.le
    calc
      _ = (1 - (u n / v n)⁻¹) * v n - (u n - v n) := by
        field_simp
        ring
      _ ≤ _ := sub_le_sub H le_rfl
  · filter_upwards [hu.eventually (eventually_gt_atTop 0),
      hv.eventually (eventually_gt_atTop 0)] with n hn hm
    have H := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hn hm)) hm.le
    rw [sub_mul, div_mul_cancel₀ _ hm.ne', one_mul] at H
    exact sub_nonpos.mpr H

/- 取 u = a(n)/n，v = log n。用 u-v 代替 v log(u/v) 时，误差的绝对值至多为 (u-v)²/u。 -/
lemma invert_log {u v : ℕ → ℝ} (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (he : Tendsto (fun n => (u n - v n - log (u n) + 1) * u n) atTop (𝓝 (-1))) :
    Tendsto (fun n => (u n - v n - log (v n) + 1) * v n - log (v n)) atTop (𝓝 (-2)) := by
  have hl := tendsto_log_atTop.comp hu
  have h₀ : Tendsto (fun n => u n - v n - log (u n)) atTop (𝓝 (-1)) := by
    have h := (he.div_atTop hu).sub_const 1
    rw [zero_sub] at h
    apply h.congr'
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with n hn
    rw [mul_div_cancel_right₀ _ hn.ne', add_sub_cancel_right]
  have hw : Tendsto (fun n => (u n - v n) / log (u n)) atTop (𝓝 1) := by
    have h := (h₀.div_atTop hl).add_const 1
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [hu.eventually (eventually_gt_atTop 1)] with n hn
    have hp := log_pos hn
    change (u n - v n - log (u n)) / log (u n) + 1 = _
    rw [sub_div, div_self hp.ne', sub_add_cancel]
  have small (k : ℕ) : Tendsto (fun n => log (u n) ^ k / u n) atTop (𝓝 0) :=
    (isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero.comp hu
  have hs : Tendsto (fun n => (u n - v n) ^ 2 / u n) atTop (𝓝 0) := by
    have h := (hw.pow 2).mul (small 2)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hu.eventually (eventually_gt_atTop 1)] with n hn
    have hp := log_pos hn
    field_simp
  have hr : Tendsto (fun n => v n / u n) atTop (𝓝 1) := by
    have h := (hw.mul (small 1)).const_sub 1
    rw [mul_zero, sub_zero] at h
    apply h.congr'
    filter_upwards [hu.eventually (eventually_gt_atTop 1)] with n hn
    have hp := log_pos hn
    have hp' : 0 < u n := by linarith
    field_simp
    ring
  have hlog : Tendsto (fun n => log (u n / v n)) atTop (𝓝 0) := by
    have h := (hr.inv₀ one_ne_zero).log (by simp)
    simpa [inv_div] using h
  have H := (((he.mul hr).add (log_correction hu hv hs)).add h₀).add hlog
  norm_num at H
  apply H.congr'
  filter_upwards [hu.eventually (eventually_gt_atTop 0),
    hv.eventually (eventually_gt_atTop 0)] with n hn hm
  rw [log_div hn.ne' hm.ne']
  field_simp
  ring

lemma normalized (hc : 1 < c) (A : ℝ) :
    Tendsto (fun n : ℕ => ((source c n : ℝ) - expansion A n) / ((n : ℝ) / log n))
      atTop (𝓝 (A - 2)) := by
  have h := (invert_log (b_top hc) (v := fun n => log n)
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) (invert_count hc)).add_const A
  rw [neg_add_eq_sub] at h
  apply h.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))]
    with n hn
  have hl := log_pos hn
  have hp : (0 : ℝ) < n := by linarith
  unfold b a expansion
  field_simp
  ring

end InverseCount

theorem OMA.solution : type_of% @OMA.S_oeis_a397443_c2.main := by
  intro c hc
  refine ⟨InverseCount.least_eventually hc, fun A => ?_⟩
  have h := InverseCount.normalized hc A
  constructor
  · intro hz
    exact sub_eq_zero.mp (tendsto_nhds_unique h hz)
  · rintro rfl
    rwa [sub_self] at h

end

