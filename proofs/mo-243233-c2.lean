import OMAStatements.S_mo_243233_c2

open Set Filter Topology OMA.S_mo_243233_c2

namespace MO243233

noncomputable section

private theorem interior {u v : ℝ → ℝ} (hl : u (-1) ≤ v (-1)) (hr : u 1 ≤ v 1)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (h : v x < u x) : x ∈ Ioo (-1 : ℝ) 1 :=
  ⟨hx.1.lt_of_ne (by rintro rfl; exact (not_lt.mpr hl) h),
   hx.2.lt_of_ne (by rintro rfl; exact (not_lt.mpr hr) h)⟩

-- 双变量比较中，两个测试函数的斜率完全相同。
theorem compareOn (H u v : ℝ → ℝ) (hu : Sub H u) (hv : Super H v)
    (hl : u (-1) ≤ v (-1)) (hr : u 1 ≤ v 1) (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
    u z ≤ v z := by
  by_contra! hn
  have hd : 0 < u z - v z := sub_pos.mpr hn
  obtain ⟨s, hs, hus⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hu.1) _ hd
  obtain ⟨t, ht, hvt⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv.1) _ hd
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.1
  let δ := min s t
  have hδ : 0 < δ := lt_min hs ht
  have hM0 := (norm_nonneg _).trans (hM z hz)
  have hN0 := (norm_nonneg _).trans (hN z hz)
  let k := (M + N + 1) / δ ^ 2
  have hk : 0 < k := by unfold k; positivity
  let K := Icc (-1 : ℝ) 1
  let F := fun p : ℝ × ℝ => u p.1 - v p.2 - k * (p.1 - p.2) ^ 2
  have hF : ContinuousOn F (K ×ˢ K) := by
    apply ContinuousOn.sub
    · exact (hu.1.comp continuous_fst.continuousOn (fun _ h => h.1)).sub
        (hv.1.comp continuous_snd.continuousOn (fun _ h => h.2))
    · fun_prop
  obtain ⟨⟨x,y⟩, ⟨hx,hy⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(z,z), hz, hz⟩ hF
  have hgap : u z - v z ≤ u x - v y - k * (x - y)^2 := by
    simpa [F] using hmax (show (z,z) ∈ K ×ˢ K from ⟨hz,hz⟩)
  have hnear : dist x y < δ := by
    by_contra! h
    rw [Real.dist_eq] at h
    have hsq : δ^2 ≤ (x-y)^2 := by
      rw [← sq_abs (x-y)]
      exact pow_le_pow_left₀ hδ.le h 2
    have he : k * δ^2 = M + N + 1 := div_mul_cancel₀ _ (by positivity)
    have h1 := hM x hx
    have h2 := hN y hy
    rw [Real.norm_eq_abs, abs_le] at h1 h2
    linarith [mul_le_mul_of_nonneg_left hsq hk.le]
  have hpen := mul_nonneg hk.le (sq_nonneg (x-y))
  have h1 := hus x hx y hy (lt_of_lt_of_le hnear (min_le_left s t))
  have h2 := hvt x hx y hy (lt_of_lt_of_le hnear (min_le_right s t))
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hxi := interior hl hr hx (by linarith)
  have hyi := interior hl hr hy (by linarith)
  have hsub := hu.2 x hxi (fun w => k * (w-y)^2) (k * (2 * (x-y))) (by
    simpa using (((hasDerivAt_id' x).sub_const y).fun_pow 2).const_mul k) (by
      apply IsMaxOn.isLocalMax _ (Icc_mem_nhds hxi.1 hxi.2)
      intro w hw
      have hh := hmax (show (w,y) ∈ K ×ˢ K from ⟨hw,hy⟩)
      change u w - v y - k * (w-y)^2 ≤ u x - v y - k * (x-y)^2 at hh
      dsimp
      linarith)
  have hsup := hv.2 y hyi (fun w => -(k * (x-w)^2)) (k * (2 * (x-y))) (by
    simpa using ((((hasDerivAt_id' y).const_sub x).fun_pow 2).const_mul k).fun_neg) (by
      apply IsMinOn.isLocalMin _ (Icc_mem_nhds hyi.1 hyi.2)
      intro w hw
      have hh := hmax (show (x,w) ∈ K ×ˢ K from ⟨hx,hw⟩)
      change u x - v w - k * (x-w)^2 ≤ u x - v y - k * (x-y)^2 at hh
      dsimp
      linarith)
  linarith


private theorem nearLeft {u : ℝ → ℝ} (hu : ContinuousOn u (Icc (-1) 1))
    (hl : u (-1) = 0) : ∃ a ∈ Ioo (-1 : ℝ) 0, |u a| < 1/16 := by
  have h := hu (-1) (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)
  rw [ContinuousWithinAt, hl] at h
  have hh : Tendsto u (𝓝[>] (-1 : ℝ)) (𝓝 0) := h.mono_left (by
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    exact mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)) Ioo_subset_Icc_self)
  have he : ∀ᶠ a in 𝓝[>] (-1 : ℝ), |u a| < 1/16 := by
    simpa [Real.dist_eq] using hh.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1/16) :
        ∀ᶠ y in 𝓝 (0 : ℝ), dist y 0 < 1/16)
  exact ((show ∀ᶠ a in 𝓝[>] (-1 : ℝ), a ∈ Ioo (-1 : ℝ) 0 from
    Ioo_mem_nhdsGT (by norm_num)).and he).exists


-- 下测试函数在左端点附近快速上升，斜率始终不低于 -1/4。
theorem exOne : ¬ ∃ u, Strong (fun p => -p - 1) u := by
  rintro ⟨u, -, hs, hl, hr⟩
  obtain ⟨a, ⟨ha, ha'⟩, hau⟩ := nearLeft hs.1 hl
  have hap : 0 < a+1 := by linarith
  let k := 8 / (a+1)
  have hk : 0 < k := by unfold k; positivity
  let φ := fun y : ℝ => (1/4 : ℝ) * (1-y) - Real.exp (-(k * (y+1)))
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hat : u a - φ a < 0 := by
    have he : Real.exp (-(8 : ℝ)) < 1/8 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num)
        (by linarith [Real.add_one_lt_exp (by norm_num : (8 : ℝ) ≠ 0)])
    have heq : k * (a + 1) = 8 := div_mul_cancel₀ _ hap.ne'
    unfold φ
    rw [heq]
    linarith [(abs_lt.mp hau).2]
  have ham : a ∈ Icc (-1 : ℝ) 1 := ⟨ha.le, by linarith⟩
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,ham⟩
    (hs.1.sub hφ.continuousOn)
  have hneg : u x - φ x < 0 := lt_of_le_of_lt (hmin ham) hat
  have hi : x ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩
    · intro he
      rw [← he, hl] at hneg
      norm_num [φ] at hneg
    · intro he
      rw [he, hr] at hneg
      simp only [φ, sub_self, mul_zero, zero_sub, neg_neg] at hneg
      exact (Real.exp_pos _).not_gt hneg
  have hd : HasDerivAt φ ((1/4) * (-1) - Real.exp (-(k * (x+1))) * (-(k * 1))) x :=
    (((hasDerivAt_id' x).const_sub 1).const_mul (1/4)).fun_sub
      ((((hasDerivAt_id' x).add_const 1).const_mul k).fun_neg.exp)
  have h := hs.2 x hi φ _ hd (hmin.isLocalMin (Icc_mem_nhds hi.1 hi.2))
  unfold φ at hneg
  have hp := Real.exp_pos (-(k * (x+1)))
  linarith [hi.1, mul_pos hp hk]

-- 次解在每个上接触点都必须 ≤ -1。用抛物线构造一个取值更大的上接触点。
theorem exThree : ¬ ∃ u, Strong (fun p => |p| + 1) u := by
  rintro ⟨u, hs, -, hl, hr⟩
  obtain ⟨a, ⟨ha, ha'⟩, hau⟩ := nearLeft hs.1 hl
  have hap : 0 < a+1 := by linarith
  let k := 1 / (a+1)^2
  have hk : 0 < k := by unfold k; positivity
  have he : k * (a+1)^2 = 1 := div_mul_cancel₀ _ (by positivity)
  let φ := fun y : ℝ => k * (y-a)^2
  have hφ : Continuous φ := by unfold φ; fun_prop
  have ham : a ∈ Icc (-1 : ℝ) 1 := ⟨ha.le, by linarith⟩
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a,ham⟩
    (hs.1.sub hφ.continuousOn)
  have hlow : -1 < u x - k * (x-a)^2 := by
    have hh : u a - k * (a-a)^2 ≤ u x - k * (x-a)^2 := hmax ham
    simp only [sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      mul_zero, sub_zero] at hh
    linarith [(abs_lt.mp hau).1]
  have hi : x ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩
    · intro h
      rw [← h, hl] at hlow
      linarith
    · intro h
      rw [h, hr] at hlow
      linarith [mul_le_mul_of_nonneg_left (show (a+1)^2 ≤ (1-a)^2 by linarith) hk.le]
  have hd : HasDerivAt φ (k * (2 * (x-a))) x := by
    simpa [φ] using (((hasDerivAt_id' x).sub_const a).fun_pow 2).const_mul k
  have h := hs.2 x hi φ _ hd (hmax.isLocalMax (Icc_mem_nhds hi.1 hi.2))
  linarith [abs_nonneg (k * (2 * (x-a))), mul_nonneg hk.le (sq_nonneg (x-a))]


private theorem regular {x : ℝ} (hx : x ≠ 0) :
    ∃ q, HasDerivAt profile q x ∧ |q| = Real.exp (|x| - 1) := by
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨Real.exp (-x-1), ?_, by rw [abs_of_pos (Real.exp_pos _), abs_of_neg h]⟩
    have hd : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y-1)) (Real.exp (-x-1)) x := by
      simpa using ((((hasDerivAt_id' x).fun_neg.sub_const 1).exp).const_sub 1)
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with y hy
    simp [profile, abs_of_neg hy]
  · refine ⟨-Real.exp (x-1), ?_, by rw [abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos h]⟩
    have hd : HasDerivAt (fun y : ℝ => 1 - Real.exp (y-1)) (-Real.exp (x-1)) x := by
      simpa using (((hasDerivAt_id' x).sub_const 1).exp.const_sub 1)
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with y hy
    simp [profile, abs_of_pos hy]

private theorem corner {φ : ℝ → ℝ} {p : ℝ} (hd : HasDerivAt φ p 0)
    (hm : IsLocalMax (fun y => profile y - φ y) 0) : |p| ≤ Real.exp (-1) := by
  have hr : HasDerivAt (fun y : ℝ => 1 - Real.exp (y-1) - φ y)
      (-Real.exp (-1) - p) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).sub_const 1).exp.const_sub 1).fun_sub hd)
  have hl : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y-1) - φ y)
      (Real.exp (-1) - p) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).fun_neg.sub_const 1).exp.const_sub 1).fun_sub hd)
  change ∀ᶠ y in 𝓝 (0 : ℝ), profile y - φ y ≤ profile 0 - φ 0 at hm
  have h1 : -Real.exp (-1) - p ≤ 0 := by
    apply le_of_tendsto (hr.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _))
    filter_upwards [hm.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    have hp : 0 < y := hy'
    rw [smul_eq_mul, zero_add]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le)
    exact sub_nonpos.mpr (by simpa [profile, abs_of_pos hp] using hy)
  have h2 : 0 ≤ Real.exp (-1) - p := by
    apply ge_of_tendsto (hl.tendsto_slope_zero.mono_left (nhdsLT_le_nhdsNE _))
    filter_upwards [hm.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    have hp : y < 0 := hy'
    rw [smul_eq_mul, zero_add]
    apply mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hp.le)
    exact sub_nonpos.mpr (by simpa [profile, abs_of_neg hp] using hy)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem exTwo : Strong (fun p => |p| - 1) profile := by
  have hc : ContinuousOn profile (Icc (-1) 1) := by unfold profile; fun_prop
  refine ⟨⟨hc, ?_⟩, ⟨hc, ?_⟩, by simp [profile], by simp [profile]⟩
  · intro x _ φ p hd hm
    by_cases hx : x = 0
    · subst x
      simp only [profile, abs_zero, zero_sub]
      linarith [corner hd hm]
    obtain ⟨q, hq, he⟩ := regular hx
    have h := hm.hasDerivAt_eq_zero (hq.fun_sub hd)
    rw [← sub_eq_zero.mp h]
    unfold profile
    linarith
  · intro x _ φ p hd hm
    by_cases hx : x = 0
    · subst x
      have hmin : IsLocalMin (fun y : ℝ => 1 - Real.exp (y-1) - φ y) 0 := by
        change ∀ᶠ y in 𝓝 (0 : ℝ), profile 0 - φ 0 ≤ profile y - φ y at hm
        filter_upwards [hm] with y hy
        have hle := Real.exp_le_exp.mpr (sub_le_sub_right (le_abs_self y) 1)
        simp only [profile, abs_zero] at hy
        linarith
      have hr : HasDerivAt (fun y : ℝ => 1 - Real.exp (y-1) - φ y)
          (-Real.exp (-1) - p) 0 := by
        simpa using ((((hasDerivAt_id' (0 : ℝ)).sub_const 1).exp.const_sub 1).fun_sub hd)
      rw [← sub_eq_zero.mp (hmin.hasDerivAt_eq_zero hr)]
      simp only [profile, abs_zero, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
      linarith
    obtain ⟨q, hq, he⟩ := regular hx
    have h := hm.hasDerivAt_eq_zero (hq.fun_sub hd)
    rw [← sub_eq_zero.mp h]
    unfold profile
    linarith


-- 两个二次多项式相切时，沿每条直线的一次项系数相等，二次项系数有序。
private theorem coefficients {p q : ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), p * t + q * t^2 ≤ 0) :
    p = 0 ∧ q ≤ 0 := by
  have hm : IsLocalMax (fun t : ℝ => p * t + q * t^2) 0 := by simpa [IsLocalMax, IsMaxFilter] using h
  have hd : HasDerivAt (fun t : ℝ => p * t + q * t^2) p 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul p).fun_add
      (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_mul q))
  have hp := hm.hasDerivAt_eq_zero hd
  refine ⟨hp, ?_⟩
  obtain ⟨t,ht,ht'⟩ := ((h.filter_mono (nhdsWithin_le_nhds :
      𝓝[>] (0 : ℝ) ≤ 𝓝 0)).and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from
        self_mem_nhdsWithin)).exists
  rw [hp, zero_mul, zero_add] at ht
  exact le_of_not_gt fun hq => (mul_pos hq (sq_pos_of_pos ht')).not_ge ht

variable {n m : ℕ}

private theorem contact {L l : Lin n} {H Q : Bil n} {x : Space n}
    (hm : IsLocalMax (fun y => quad l Q y - quad L H y) x)
    (v : Space n) :
    l v + Q x v + Q v x = L v + H x v + H v x ∧ Q v v ≤ H v v := by
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0
  change ∀ᶠ y in 𝓝 x, quad l Q y - quad L H y ≤ quad l Q x - quad L H x at hm
  have h := coefficients (p := l v + Q x v + Q v x - (L v + H x v + H v x))
      (q := Q v v - H v v) (by
    filter_upwards [ht.eventually hm] with t h
    simp only [quad, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul] at h
    linarith only [h])
  exact ⟨sub_eq_zero.mp h.1, sub_nonpos.mp h.2⟩

private theorem gen_mono {L l : Lin n} {H Q : Bil n} {x : Space n}
    (hm : IsLocalMax (fun y => quad l Q y - quad L H y) x)
    (b : Control → Space n) (σ : Control → Fin m → Space n) (a : Control) :
    genOp b σ l Q x a ≤ genOp b σ L H x a := by
  unfold genOp
  rw [(contact hm (b a)).1]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => (contact hm (σ a i)).2)

private theorem gen_scale (Q : Bil n) (l : Lin n) (b : Control → Space n)
    (σ : Control → Fin m → Space n) (x : Space n) (a : Control) (k : ℝ) :
    genOp b σ l ((-k) • Q) x a =
      l (b a) - k * (Q x (b a) + Q (b a) x + ∑ i, Q (σ a i) (σ a i)) := by
  simp only [genOp, smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring


-- 取 k = f/T 得到解。让 k 从两侧趋于 f/T，夹住任意其他解。
private theorem ellipsoid (Q : Bil n) (R c f T : ℝ) (l : Lin n)
    (b : Control → Space n) (σ : Control → Fin m → Space n)
    (hK : IsCompact {x | Q x x ≤ R}) (hf : 0 < f) (hT : 0 < T)
    (ha : ∃ a, b a = 0 ∧ (∑ i, Q (σ a i) (σ a i)) = T)
    (hl : ∀ a, 0 ≤ l (b a))
    (hQ : ∀ x, Q x x < R → ∀ a,
      Q x (b a) + Q (b a) x + (∑ i, Q (σ a i) (σ a i)) ≤ T) :
    ∃ u, Dirichlet Q R b σ (fun _ => f) (fun x => c + l x) u ∧
      ∀ v, Dirichlet Q R b σ (fun _ => f) (fun x => c + l x) v →
        EqOn v u {x | Q x x ≤ R} := by
  obtain ⟨a₀,hb,hσ⟩ := ha
  let K := {x | Q x x ≤ R}
  let P := fun k : ℝ => quad l ((-k) • Q)
  let w := fun (k : ℝ) (x : Space n) => c + k * R + P k x
  let k₀ := f / T
  have hk₀ : 0 < k₀ := div_pos hf hT
  have hmul : k₀ * T = f := div_mul_cancel₀ f hT.ne'
  have hform (k : ℝ) (x : Space n) :
      w k x = c + l x + k * (R - Q x x) := by
    simp only [w, P, quad, smul_apply, smul_eq_mul]
    ring
  have hcont (k : ℝ) : Continuous (w k) := by
    simp_rw [funext (hform k)]
    fun_prop
  have hbd (k : ℝ) (x : Space n) (hx : Q x x = R) : w k x = c + l x := by
    simp [hform, hx]
  have hmem (x : Space n) (hx : Q x x < R) : K ∈ 𝓝 x := by
    have h : ∀ᶠ y in 𝓝 x, Q y y < R :=
      (Q.continuous.clm_apply continuous_id).continuousAt.tendsto.eventually
        (eventually_lt_nhds hx)
    exact h.mono fun _ hy => hy.le
  have hbest (k : ℝ) (x : Space n) :
      genOp b σ l ((-k) • Q) x a₀ + f = f - k*T := by
    rw [gen_scale, hb, hσ]
    simp
    <;> ring
  have hbound (k : ℝ) (hk : 0 < k) (x : Space n) (hx : Q x x < R) (a : Control) :
      f - k*T ≤ genOp b σ l ((-k) • Q) x a + f := by
    rw [gen_scale]
    linarith only [hl a, mul_le_mul_of_nonneg_left (hQ x hx a) hk.le]
  refine ⟨w k₀, ⟨(hcont k₀).continuousOn, hbd k₀, ?_⟩, ?_⟩
  · intro x hx L H
    constructor
    · intro hm a
      have hmax : IsLocalMax (fun y => P k₀ y - quad L H y) x := by
        change ∀ᶠ y in 𝓝 x, w k₀ y - quad L H y ≤ w k₀ x - quad L H x at hm
        filter_upwards [hm] with y hy
        unfold w at hy
        linarith only [hy]
      have hmono := gen_mono hmax b σ a
      linarith only [hmono, hbound k₀ hk₀ x hx a, hmul]
    · intro hm ε hε
      have hmax : IsLocalMax (fun y => quad L H y - P k₀ y) x := by
        change ∀ᶠ y in 𝓝 x, w k₀ x - quad L H x ≤ w k₀ y - quad L H y at hm
        filter_upwards [hm] with y hy
        unfold w at hy
        linarith only [hy]
      refine ⟨a₀, ?_⟩
      linarith only [gen_mono hmax b σ a₀, hbest k₀ x, hmul, hε]
  · intro v hv z hz
    have ht : ContinuousAt (fun k => w k z) k₀ := by
      simp_rw [hform]
      fun_prop
    apply le_antisymm
    · apply ge_of_tendsto (ht.tendsto.mono_left (nhdsWithin_le_nhds :
        𝓝[>] k₀ ≤ 𝓝 k₀))
      filter_upwards [self_mem_nhdsWithin] with k hk
      have hgt : k₀ < k := hk
      by_contra! hbad
      obtain ⟨x,hx,hm⟩ := hK.exists_isMaxOn ⟨z,hz⟩
        (hv.1.sub (hcont k).continuousOn)
      have hpos : 0 < v x - w k x := (sub_pos.mpr hbad).trans_le (hm hz)
      have hi : Q x x < R := lt_of_le_of_ne hx (by
        intro he
        rw [hv.2.1 x he, hbd k x he] at hpos
        exact (lt_irrefl _) ((sub_pos.mp hpos)))
      have hmax : IsLocalMax (fun y => v y - P k y) x := by
        have hh : ∀ᶠ y in 𝓝 x, v y - w k y ≤ v x - w k x := hm.isLocalMax (hmem x hi)
        filter_upwards [hh] with y hy
        unfold w at hy
        linarith only [hy]
      have h := (hv.2.2 x hi l ((-k) • Q)).1 hmax a₀
      linarith only [h, hbest k x, hmul, mul_lt_mul_of_pos_right hgt hT]
    · apply le_of_tendsto (ht.tendsto.mono_left (nhdsWithin_le_nhds :
        𝓝[<] k₀ ≤ 𝓝 k₀))
      filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds hk₀).filter_mono
        nhdsWithin_le_nhds] with k hk hkpos
      have hlt : k < k₀ := hk
      by_contra! hbad
      obtain ⟨x,hx,hm⟩ := hK.exists_isMinOn ⟨z,hz⟩
        (hv.1.sub (hcont k).continuousOn)
      have hneg : v x - w k x < 0 := (hm hz).trans_lt (sub_neg.mpr hbad)
      have hi : Q x x < R := lt_of_le_of_ne hx (by
        intro he
        rw [hv.2.1 x he, hbd k x he] at hneg
        exact (lt_irrefl _) (sub_neg.mp hneg))
      have hmin : IsLocalMin (fun y => v y - P k y) x := by
        have hh : ∀ᶠ y in 𝓝 x, v x - w k x ≤ v y - w k y := hm.isLocalMin (hmem x hi)
        filter_upwards [hh] with y hy
        unfold w at hy
        linarith only [hy]
      obtain ⟨a,ha⟩ := (hv.2.2 x hi l ((-k) • Q)).2 hmin (f-k*T)
        (by linarith only [hmul, mul_lt_mul_of_pos_right hlt hT])
      exact (hbound k hkpos x hi a).not_gt ha

end
end MO243233

open MO243233

theorem OMA.solution : type_of% @OMA.S_mo_243233_c2.main := by
  refine ⟨?_, compareOn, exOne, ⟨exTwo, ?_⟩, exThree⟩
  · intro d r Q R c f T l b σ _ hK hf hT _ _ ha hl hQ
    exact ellipsoid Q R c f T l b σ hK hf hT ha hl hQ
  · intro u hu x hx
    exact le_antisymm
      (compareOn _ _ _ hu.1 exTwo.2.1 (by rw [hu.2.2.1, exTwo.2.2.1])
        (by rw [hu.2.2.2, exTwo.2.2.2]) x hx)
      (compareOn _ _ _ exTwo.1 hu.2.1 (by rw [hu.2.2.1, exTwo.2.2.1])
        (by rw [hu.2.2.2, exTwo.2.2.2]) x hx)

