import OMAStatements.S_mo_395137_c2

open Real Filter Set OMA.S_mo_395137_c2
open scoped Topology

noncomputable section

namespace LogDiffusion

/- 在很短的闭矩形上用最大值原理，侧边界的严格不等式由连续性给出。
这一步不要求解的导数在初始面连续。 -/

private lemma second_nonpos {f : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt f x)
    (hm : IsLocalMax f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hp
  have hn := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hm, hn] with y hy hz
    exact le_antisymm hy hz
  have := he.deriv.deriv_eq
  simp at this
  linarith

private lemma rectangle (F : ℝ → ℝ → ℝ) (x : ℝ)
    (hc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hi : ∀ y, F 0 y ≤ 0) (hs : ∀ y, y ≠ x → F 0 y < 0)
    (hp : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, x), 0 < p.1 →
      ∃ d, HasDerivAt (fun t => F t p.2) d p.1 ∧
        (0 ≤ d → 0 < deriv (deriv (F p.1)) p.2)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), F t x ≤ 0 := by
  obtain ⟨r, hr, hrect⟩ := Metric.eventually_nhds_iff.mp hp
  let a := x - r/2
  let b := x + r/2
  have ha : a < x := by dsimp [a]; linarith
  have hb : x < b := by dsimp [b]; linarith
  have side (y : ℝ) (hy : y ≠ x) : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t y < 0 := by
    have cy : Continuous (fun t => F t y) :=
      hc.comp (continuous_id.prodMk continuous_const)
    exact (cy.continuousAt.eventually_lt continuousAt_const (hs y hy)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hside⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    ((side a ha.ne).and (side b hb.ne'))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with t ht htr htd
  change 0 < t at ht
  change t < r at htr
  change t < δ at htd
  by_contra! htpos
  have hmem : (t,x) ∈ Icc 0 t ×ˢ Icc a b := ⟨⟨ht.le, le_rfl⟩, ha.le, hb.le⟩
  obtain ⟨⟨s,y⟩, ⟨⟨hs0,hst⟩,hay,hyb⟩, hmax⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨_,hmem⟩ hc.continuousOn
  have hle (v z : ℝ) (hv : v ∈ Icc 0 t) (hz : z ∈ Icc a b) : F v z ≤ F s y :=
    hmax (a := (v,z)) ⟨hv,hz⟩
  have hpos : 0 < F s y := htpos.trans_le (hmax hmem)
  change 0 ≤ s at hs0
  change s ≤ t at hst
  change a ≤ y at hay
  change y ≤ b at hyb
  have hs' : 0 < s := hs0.lt_of_ne (by rintro rfl; exact (hi y).not_gt hpos)
  have hbound := hside (show s ∈ Ioo 0 δ from ⟨hs', hst.trans_lt htd⟩)
  have hya : a < y := hay.lt_of_ne (by intro e; rw [← e] at hpos; linarith [hbound.1])
  have hyb' : y < b := hyb.lt_of_ne (by intro e; rw [e] at hpos; linarith [hbound.2])
  have hd : dist (s,y) (0,x) < r := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    dsimp [a,b] at hya hyb' ⊢
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  obtain ⟨d, hder, himp⟩ := hrect hd hs'
  have hnon : 0 ≤ d := by
    have hl := (hasDerivWithinAt_iff_tendsto_slope' (show s ∉ Iio s from lt_irrefl s)).mp
      hder.hasDerivWithinAt
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs')]
      with v hv hv0
    change v < s at hv
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hle v y ⟨le_of_lt hv0, hv.le.trans hst⟩
      ⟨hay,hyb⟩)) (sub_nonpos.mpr hv.le)
  have cm : Continuous (F s) := hc.comp (continuous_const.prodMk continuous_id)
  apply (second_nonpos cm.continuousAt _).not_gt (himp hnon)
  filter_upwards [Ioo_mem_nhds hya hyb'] with z hz
  exact hle s z ⟨hs0,hst⟩ ⟨hz.1.le,hz.2.le⟩

private lemma profile_pos (x : ℝ) : 0 < profile x := by
  unfold profile
  have := cosh_pos x
  positivity

private lemma profile_cont : Continuous profile :=
  continuous_const.div (continuous_cosh.pow 2) (fun x => pow_ne_zero _ (cosh_pos x).ne')

private lemma shape (c : ℝ) (hc : 0 < c) :
    Differentiable ℝ (fun y => log (c * profile y)) ∧
    ∀ y, HasDerivAt (deriv (fun z => log (c * profile z))) (-profile y) y := by
  have h (y : ℝ) : HasDerivAt (fun z => log (c * profile z))
      (-2 * (sinh y / cosh y)) y := by
    have he : (fun z => log (c * profile z)) =
        (fun z => log c + log 2 - 2 * log (cosh z)) := by
      funext z
      rw [log_mul hc.ne' (profile_pos z).ne', profile, log_div (by norm_num)
        (pow_ne_zero 2 (cosh_pos z).ne'), log_pow]
      push_cast
      ring
    rw [he]
    apply ((hasDerivAt_const y (log c + log 2)).fun_sub
      (((hasDerivAt_cosh y).log (cosh_pos y).ne').const_mul 2)).congr_deriv
    ring
  refine ⟨fun y => (h y).differentiableAt, ?_⟩
  have hd : deriv (fun z => log (c * profile z)) = (fun y => -2 * (sinh y / cosh y)) :=
    funext fun y => (h y).deriv
  rw [hd]
  intro y
  apply (((hasDerivAt_sinh y).fun_div (hasDerivAt_cosh y) (cosh_pos y).ne').const_mul (-2)).congr_deriv
  rw [← sq, ← sq, cosh_sq_sub_sinh_sq, profile]
  ring

private lemma barrier_space (f g : ℝ → ℝ) (a b k x y : ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : Differentiable ℝ (deriv f)) (hg' : Differentiable ℝ (deriv g)) :
    deriv (deriv (fun z => a * (f z - g z) - b - k * (z-x)^2)) y =
      a * (deriv (deriv f) y - deriv (deriv g) y) - 2*k := by
  have h : deriv (fun z => a * (f z - g z) - b - k * (z-x)^2) =
      fun z => a * (deriv f z - deriv g z) - k * (2 * (z-x)) := by
    funext z
    have hz := ((((hf z).hasDerivAt.fun_sub (hg z).hasDerivAt).const_mul a).sub_const b).fun_sub
      ((((hasDerivAt_id' z).sub_const x).pow 2).const_mul k)
    simpa using hz.deriv
  rw [h]
  have hy := (((hf' y).hasDerivAt.fun_sub (hg' y).hasDerivAt).const_mul a).fun_sub
    ((((hasDerivAt_id' y).sub_const x).const_mul 2).const_mul k)
  rw [hy.deriv]
  ring

variable {u : ℝ → ℝ → ℝ}

private lemma log_cont {g : ℝ → ℝ} (hu : Solution g u) :
    Continuous (fun p : ℝ × ℝ => w u (max p.1 0) p.2) :=
  hu.cont.log fun _ => (hu.pos _ (le_max_right _ _) _).ne'

/- 对任意符号 a，控制 a * (log u - log g) 在初始点的上右导数。 -/
private lemma slope_bound (hu : Solution profile u) (a b x : ℝ) (hb : -a < b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a * (w u t x - w u 0 x) ≤ b * t := by
  let k := (a + b) * profile x / 4
  have hk : 0 < k := by
    have : 0 < a + b := by linarith
    exact div_pos (mul_pos this (profile_pos x)) (by norm_num)
  let F := fun t y => a * (w u (max t 0) y - w u 0 y) - b*t - k*(y-x)^2
  have hw0 : Continuous (w u 0) := by
    have h : Continuous (fun y => w u (max 0 0) y) :=
      (log_cont hu).comp (continuous_const.prodMk continuous_id)
    simpa using h
  have hc : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
    exact ((continuous_const.mul ((log_cont hu).sub (hw0.comp continuous_snd))).sub
      (continuous_const.mul continuous_fst)).sub
        (continuous_const.mul ((continuous_snd.sub continuous_const).pow 2))
  have hi (y : ℝ) : F 0 y ≤ 0 := by
    simpa [F] using mul_nonneg hk.le (sq_nonneg (y-x))
  have hs (y : ℝ) (hy : y ≠ x) : F 0 y < 0 := by
    simpa [F] using mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
  have hh : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, x),
      2*k < a * profile p.2 + b * u (max p.1 0) p.2 := by
    have H : Continuous (fun p : ℝ × ℝ => a * profile p.2 + b * u (max p.1 0) p.2) :=
      (continuous_const.mul (profile_cont.comp continuous_snd)).add (continuous_const.mul hu.cont)
    apply continuousAt_const.eventually_lt H.continuousAt
    simp only [max_self, hu.init]
    dsimp [k] at hk ⊢
    linarith
  have hiw : w u 0 = (fun y => log (1 * profile y)) := by
    funext y
    simp [w,hu.init]
  have H0 := shape 1 one_pos
  rw [← hiw] at H0
  have aux : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t x ≤ 0 := by
    apply rectangle F x hc hi hs
    filter_upwards [hh] with p hp
    rcases p with ⟨t,y⟩
    dsimp only at hp ⊢
    intro ht
    rw [max_eq_left ht.le] at hp
    have hu0 := hu.pos t ht.le y
    have hw : HasDerivAt (fun s => w u (max s 0) y) (curvature u t y / u t y) t := by
      apply ((hu.pde t ht y).log hu0.ne').congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds ht] with s hs0
      exact congrArg (fun v => w u v y) (max_eq_left (le_of_lt hs0))
    have hd := ((((hw.sub_const (w u 0 y)).const_mul a).fun_sub
      ((hasDerivAt_id' t).const_mul b)).sub_const (k*(y-x)^2))
    refine ⟨_, hd, ?_⟩
    intro hD
    change 0 < deriv (deriv (fun z =>
      a * (w u (max t 0) z - w u 0 z) - b*t - k*(z-x)^2)) y
    rw [max_eq_left ht.le, barrier_space _ _ _ _ _ _ _ (hu.space t ht) H0.1
      (hu.space₂ t ht) (fun z => (H0.2 z).differentiableAt), (H0.2 y).deriv]
    change 0 < a * (curvature u t y - -profile y) - 2*k
    field_simp at hD
    linarith
  filter_upwards [aux, self_mem_nhdsWithin] with t ht hp
  simpa [F, max_eq_left (le_of_lt (show 0 < t from hp)), sub_nonpos] using ht

private lemma initial_deriv (hu : Solution profile u) (x : ℝ) :
    HasDerivWithinAt (fun t => u t x) (-profile x) (Ici 0) 0 := by
  have hd : HasDerivWithinAt (fun t => w u t x) (-1) (Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 from self_notMem_Ioi),
      tendsto_order]
    constructor
    · intro b hb
      obtain ⟨c,hbc,hc⟩ := exists_between hb
      filter_upwards [slope_bound hu (-1) (-c) x (by linarith), self_mem_nhdsWithin]
        with t h ht
      rw [slope_def_field, sub_zero, lt_div_iff₀ (show 0 < t from ht)]
      linarith [mul_lt_mul_of_pos_right hbc (show 0 < t from ht)]
    · intro b hb
      obtain ⟨c,hc,hcb⟩ := exists_between hb
      filter_upwards [slope_bound hu 1 c x hc, self_mem_nhdsWithin] with t h ht
      rw [slope_def_field, sub_zero, div_lt_iff₀ (show 0 < t from ht)]
      linarith [mul_lt_mul_of_pos_right hcb (show 0 < t from ht)]
  have he := hd.Ici_of_Ioi.exp
  rw [show exp (w u 0 x) * -1 = -profile x by
    rw [w, exp_log (hu.pos 0 le_rfl x), hu.init]; ring] at he
  exact he.congr_of_mem (fun t ht => (exp_log (hu.pos t ht x)).symm) self_mem_Ici

/- 显式解 (1-t)g 在 t = 1 消失。任取 0 ≤ a < 1，在 a 处接上
假定存在的全局解的缩放副本。时间与振幅同时缩放，方程保持不变。 -/

private def splice (u : ℝ → ℝ → ℝ) (a t x : ℝ) : ℝ :=
  if t ≤ a then (1-t) * profile x else (1-a) * u ((t-a)/(1-a)) x

private lemma after (hu : Solution profile u) {a t : ℝ} (ht : a ≤ t) (x : ℝ) :
    splice u a t x = (1-a) * u ((t-a)/(1-a)) x := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [splice,hu.init]
  · simp [splice,not_le.mpr h]

private lemma splice_cont (hu : Solution profile u) {a : ℝ} (ha : a < 1) :
    Continuous (fun p : ℝ × ℝ => splice u a (max p.1 0) p.2) := by
  have hl : Continuous (fun p : ℝ × ℝ => (1-max p.1 0) * profile p.2) :=
    (continuous_const.sub (continuous_fst.max continuous_const)).mul
      (profile_cont.comp continuous_snd)
  have hr : Continuous (fun p : ℝ × ℝ =>
      (1-a) * u (max ((max p.1 0-a)/(1-a)) 0) p.2) :=
    continuous_const.mul (hu.cont.comp
      ((((continuous_fst.max continuous_const).sub continuous_const).div_const _).prodMk
        continuous_snd))
  have he := hl.if_le hr (continuous_fst.max (continuous_const (y := (0 : ℝ)))) (continuous_const (y := a))
    (by intro p hp; simp [hp,hu.init])
  apply he.congr
  intro p
  dsimp [splice]
  split_ifs with ht
  · rfl
  · rw [max_eq_left (div_nonneg (sub_nonneg.mpr (le_of_not_ge ht)) (sub_nonneg.mpr ha.le))]

private lemma splice_space (hu : Solution profile u) {a t : ℝ} (ha : a < 1) :
    Differentiable ℝ (w (splice u a) t) ∧ Differentiable ℝ (deriv (w (splice u a) t)) ∧
    (∀ x, curvature (splice u a) t x =
      if t ≤ a then -profile x else curvature u ((t-a)/(1-a)) x) := by
  by_cases ht : t ≤ a
  · have hw : w (splice u a) t = fun z => log ((1-t) * profile z) := by
      funext z
      simp [w,splice, ht]
    obtain ⟨h,h'⟩ := shape (1-t) (sub_pos.mpr (ht.trans_lt ha))
    rw [← hw] at h h'
    exact ⟨h,fun x => (h' x).differentiableAt,fun x =>
      (h' x).deriv.trans (if_pos ht).symm⟩
  · have hs : 0 < (t-a)/(1-a) :=
      div_pos (sub_pos.mpr (lt_of_not_ge ht)) (sub_pos.mpr ha)
    have h := hu.space _ hs
    have hw : w (splice u a) t = fun z => log (1-a) + w u ((t-a)/(1-a)) z := by
      funext z
      rw [w, after hu (le_of_not_ge ht), log_mul (sub_pos.mpr ha).ne'
        (hu.pos _ hs.le z).ne']
      rfl
    have hd : deriv (w (splice u a) t) = deriv (w u ((t-a)/(1-a))) := by
      rw [hw]
      funext z
      exact ((h z).hasDerivAt.const_add (log (1-a))).deriv
    refine ⟨hw.symm ▸ (show Differentiable ℝ (fun z =>
      log (1-a) + w u ((t-a)/(1-a)) z) from fun z => ((h z).hasDerivAt.const_add _).differentiableAt), ?_, ?_⟩
    · rw [hd]
      exact hu.space₂ _ hs
    · intro x
      rw [curvature, hd, if_neg ht]
      rfl

private lemma splice_time (hu : Solution profile u) {a t : ℝ} (ha : a < 1) (x : ℝ) :
    HasDerivAt (fun s => splice u a s x) (curvature (splice u a) t x) t := by
  rw [(splice_space hu ha).2.2 x]
  have hl (v : ℝ) : HasDerivAt (fun s => (1-s) * profile x) (-profile x) v := by
    simpa using ((hasDerivAt_id' v).const_sub 1).mul_const (profile x)
  have hr (v : ℝ) : HasDerivAt (fun s => (s-a)/(1-a)) (1/(1-a)) v :=
    ((hasDerivAt_id' v).sub_const a).div_const (1-a)
  have hc := (sub_pos.mpr ha).ne'
  rcases lt_trichotomy t a with ht | ht | ht
  · rw [if_pos ht.le]
    apply (hl t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    exact if_pos (le_of_lt hs)
  · subst t
    rw [if_pos le_rfl]
    have h₁ : HasDerivWithinAt (fun s => splice u a s x) (-profile x) (Iic a) a :=
      (hl a).hasDerivWithinAt.congr_of_mem (fun s hs => if_pos hs) self_mem_Iic
    have hd : HasDerivWithinAt (fun r => u r x) (-profile x) (Ici 0)
        ((fun s => (s-a)/(1-a)) a) := by
      simpa using initial_deriv hu x
    have hm : MapsTo (fun s => (s-a)/(1-a)) (Ici a) (Ici 0) :=
      fun s hs => div_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ha.le)
    have h₂ := ((hd.comp a (hr a).hasDerivWithinAt hm).const_mul (1-a))
    rw [show (1-a) * (-profile x * (1/(1-a))) = -profile x by field_simp] at h₂
    have h₃ : HasDerivWithinAt (fun s => splice u a s x) (-profile x) (Ici a) a :=
      h₂.congr_of_mem (fun s hs => after hu hs x) self_mem_Ici
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using h₁.union h₃
  · rw [if_neg (not_le.mpr ht)]
    have hs : 0 < (t-a)/(1-a) := div_pos (sub_pos.mpr ht) (sub_pos.mpr ha)
    have hd := ((hu.pde _ hs x).comp t (hr t)).const_mul (1-a)
    rw [show (1-a) * (curvature u ((t-a)/(1-a)) x * (1/(1-a))) =
      curvature u ((t-a)/(1-a)) x by field_simp] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s h
    exact after hu (le_of_lt h) x

private lemma spliced (hu : Solution profile u) {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) :
    Solution profile (splice u a) where
  cont := splice_cont hu ha
  pos := by
    intro t _ x
    by_cases ht : t ≤ a
    · rw [splice, if_pos ht]
      exact mul_pos (sub_pos.mpr (ht.trans_lt ha)) (profile_pos x)
    · have hs : 0 < (t-a)/(1-a) :=
        div_pos (sub_pos.mpr (lt_of_not_ge ht)) (sub_pos.mpr ha)
      rw [splice, if_neg ht]
      exact mul_pos (sub_pos.mpr ha) (hu.pos _ hs.le x)
  init := by funext x; simp [splice,ha0]
  space := fun _ _ => (splice_space hu ha).1
  space₂ := fun _ _ => (splice_space hu ha).2.1
  pde := fun _ _ x => splice_time hu ha x

theorem ill_posed : ¬ ∃ u, Solution profile u ∧
    ∀ v, Solution profile v → ∀ t : ℝ, 0 ≤ t → ∀ x, v t x = u t x := by
  rintro ⟨u,hu,huniq⟩
  have hc : Continuous (fun t : ℝ => u (max t 0) 0) :=
    hu.cont.comp (continuous_id.prodMk continuous_const)
  have hlim : Tendsto (fun t : ℝ => u (max t 0) 0) (𝓝[<] 1) (𝓝 (u 1 0)) := by
    simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have he : (fun t : ℝ => u (max t 0) 0) =ᶠ[𝓝[<] 1] fun t => (1-t) * profile 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht0
    have h0 : 0 ≤ t := le_of_lt ht0
    rw [max_eq_left h0, ← huniq _ (spliced hu h0 ht) t h0 0, splice, if_pos le_rfl]
  have hzero : Tendsto (fun t : ℝ => (1-t) * profile 0) (𝓝[<] 1) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => (1-t) * profile 0) := by fun_prop
    simpa using (h.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  exact (hu.pos 1 zero_le_one 0).ne' (tendsto_nhds_unique (hlim.congr' he) hzero)

/- 数值格式。两次中值定理把中心二阶差分化为邻近一点的二阶导数。 -/

private lemma centered (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv f)) (x h : ℝ) (hh : 0 < h) :
    ∃ y, |y-x| ≤ h ∧ f (x+h) + f (x-h) - 2*f x = h^2 * deriv (deriv f) y := by
  let F := fun z => f (x+z) + f (x-z)
  let D := fun z => deriv f (x+z) - deriv f (x-z)
  have d (z : ℝ) : HasDerivAt F (D z) z := by
    have hp := ((hf (x+z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_add x))
    have hm := ((hf (x-z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_sub x))
    simpa [F,D,Function.comp_def, sub_eq_add_neg] using hp.fun_add hm
  obtain ⟨c, ⟨hc, hch⟩, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F D hh
    (fun z _ => (d z).continuousAt.continuousWithinAt) (fun z _ => d z)
    (fun z => z^2) (fun z => 2*z) (continuous_id.pow 2).continuousOn
    (fun z _ => by simpa using (hasDerivAt_id' z).fun_pow 2)
  have hlt : x-c < x+c := by linarith
  obtain ⟨y,⟨hy,hy'⟩,hey⟩ := exists_deriv_eq_slope (deriv f) hlt hd.continuous.continuousOn
    hd.differentiableOn
  refine ⟨y,abs_le.mpr ⟨by linarith, by linarith⟩,?_⟩
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hey
  simp only [F,D,zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero] at he
  apply mul_right_cancel₀ (show (2:ℝ)*c ≠ 0 by positivity)
  linear_combination -he - h^2 * hey

private lemma time_increment {g : ℝ → ℝ} (hu : Solution g u) (t τ x : ℝ)
    (ht : 0 ≤ t) (hτ : 0 < τ) :
    ∃ s ∈ Ioo t (t+τ), w u (t+τ) x - w u t x =
      τ * (exp (-w u s x) * curvature u s x) := by
  have hc : Continuous (fun v => w u (max v 0) x) :=
    (log_cont hu).comp (continuous_id.prodMk continuous_const)
  have hc' : ContinuousOn (fun v => w u v x) (Icc t (t+τ)) := by
    apply hc.continuousOn.congr
    intro v hv
    simp only [max_eq_left (ht.trans hv.1)]
  have hd (v : ℝ) (hv : v ∈ Ioo t (t+τ)) :
      HasDerivAt (fun r => w u r x) (exp (-w u v x) * curvature u v x) v := by
    have hv0 := ht.trans_lt hv.1
    have hp := hu.pos v hv0.le x
    apply ((hu.pde v hv0 x).log hp.ne').congr_deriv
    rw [w, exp_neg,exp_log hp,div_eq_mul_inv,mul_comm]
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun v => w u v x)
    (fun v => exp (-w u v x) * curvature u v x) (lt_add_of_pos_right t hτ) hc' hd
  rw [add_sub_cancel_left, eq_div_iff hτ.ne'] at he
  exact ⟨s,hs,he.symm.trans (mul_comm _ _)⟩

private lemma exp_lip {p q B : ℝ} (hp : exp p ≤ B) (hq : exp q ≤ B) :
    |exp p - exp q| ≤ B * |p-q| := by
  have h (x y : ℝ) (hx : exp x ≤ B) : exp x - exp y ≤ B * |x-y| := by
    have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
    rw [← exp_add, show x + (y-x) = y by ring] at h₁
    calc
      _ ≤ exp x * (x-y) := by linarith
      _ ≤ exp x * |x-y| := mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos x).le
      _ ≤ _ := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h' := h q p hq
  rw [abs_sub_comm q p] at h'
  exact abs_le.mpr ⟨by linarith,h p q hp⟩

/- CFL 条件使三个权重非负且和为 1。 -/
private def mix (r a b c : ℝ) := a + r * (b+c-2*a)

private lemma mix_mono {r a b c a' b' c' : ℝ} (hr : 0 ≤ r) (hr' : 2*r ≤ 1)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') : mix r a b c ≤ mix r a' b' c' := by
  unfold mix
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr'),
    mul_le_mul_of_nonneg_left hb hr, mul_le_mul_of_nonneg_left hc hr]

private lemma mix_bound {r a b c B : ℝ} (hr : 0 ≤ r) (hr' : 2*r ≤ 1)
    (ha : exp (-a) ≤ B) (hb : exp (-b) ≤ B) (hc : exp (-c) ≤ B) :
    exp (-mix r a b c) ≤ B := by
  have hp := (exp_pos _).trans_le ha
  have aux (v : ℝ) (hv : exp (-v) ≤ B) : -log B ≤ v := by
    have := log_le_log (exp_pos _) hv
    rw [log_exp] at this
    linarith
  have H := mix_mono hr hr' (aux a ha) (aux b hb) (aux c hc)
  rw [show mix r (-log B) (-log B) (-log B) = -log B by unfold mix; ring] at H
  exact (exp_le_exp.mpr (show -mix r a b c ≤ log B by linarith)).trans_eq (exp_log hp)

private lemma mix_error {r a b c E : ℝ} (hr : 0 ≤ r) (hr' : 2*r ≤ 1)
    (ha : |a| ≤ E) (hb : |b| ≤ E) (hc : |c| ≤ E) : |mix r a b c| ≤ E := by
  rw [abs_le] at ha hb hc ⊢
  constructor
  · calc
      -E = mix r (-E) (-E) (-E) := by unfold mix; ring
      _ ≤ _ := mix_mono hr hr' ha.1 hb.1 hc.1
  · calc
      _ ≤ mix r E E E := mix_mono hr hr' ha.2 hb.2 hc.2
      _ = _ := by unfold mix; ring

private lemma deviation {B E h τ v z p q d : ℝ} (hB : 0 < B)
    (hv : exp (-v) ≤ B) (hz : exp (-z) ≤ B) (he : |v-z| ≤ E)
    (hp : |p| ≤ B) (hs : |p-q| ≤ B*h)
    (ht : |d-exp (-z)*q| ≤ B*τ) :
    |exp (-v)*p-d| ≤ B^2*E + (B^2*h + B*τ) := by
  have ha : |exp (-v) - exp (-z)| ≤ B*E := by
    have H := exp_lip hv hz
    rw [show -v - -z = -(v-z) by ring, abs_neg] at H
    exact H.trans (mul_le_mul_of_nonneg_left he hB.le)
  have h₁ : |(exp (-v)-exp (-z))*p| ≤ B^2*E := by
    rw [abs_mul, show B^2*E = B*E*B by ring]
    exact mul_le_mul ha hp (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h₂ : |exp (-z)*(p-q)| ≤ B^2*h := by
    rw [abs_mul,abs_of_pos (exp_pos _), show B^2*h = B*(B*h) by ring]
    exact mul_le_mul hz hs (abs_nonneg _) hB.le
  rw [abs_sub_comm] at ht
  rw [show exp (-v)*p-d = (exp (-v)-exp (-z))*p +
      (exp (-z)*(p-q) + (exp (-z)*q-d)) by ring]
  exact (abs_add_le _ _).trans (add_le_add h₁ ((abs_add_le _ _).trans (add_le_add h₂ ht)))

private lemma step {B E h τ a b c z l m p d : ℝ}
    (hh : 0 < h) (ht : 0 < τ) (hcfl : 2*τ*B ≤ h^2)
    (ha : exp (-a) ≤ B) (hb : exp (-b) ≤ B) (hc : exp (-c) ≤ B)
    (hea : |a-z| ≤ E) (heb : |b-l| ≤ E) (hec : |c-m| ≤ E)
    (hxx : l+m-2*z = h^2*p) (herr : |exp (-a)*p-d| ≤ B^2*E + (B^2*h + B*τ)) :
    exp (-mix (τ * exp (-a) / h^2) a b c) ≤ B ∧
    |mix (τ * exp (-a) / h^2) a b c - (z + τ*d)| ≤
      (1+τ*B^2)*E + τ*(B^2*h+B*τ) := by
  let r := τ * exp (-a) / h^2
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : 2*r ≤ 1 := by
    dsimp [r]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < h^2), one_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*τ)).trans hcfl
  refine ⟨mix_bound hr hr' ha hb hc, ?_⟩
  have hmul : r*(l+m-2*z) = τ * exp (-a) * p := by
    rw [hxx]
    dsimp [r]
    field_simp
  have hid : mix r a b c - (z+τ*d) =
      mix r (a-z) (b-l) (c-m) + τ*(exp (-a)*p-d) := by
    unfold mix
    linear_combination hmul
  change |mix r a b c - (z+τ*d)| ≤ _
  rw [hid]
  calc
    _ ≤ |mix r (a-z) (b-l) (c-m)| + |τ*(exp (-a)*p-d)| := abs_add_le _ _
    _ ≤ E + τ * (B^2*E + (B^2*h + B*τ)) := by
      rw [abs_mul,abs_of_pos ht]
      exact add_le_add (mix_error hr hr' hea heb hec) (mul_le_mul_of_nonneg_left herr ht.le)
    _ = _ := by ring

private def budget (B h τ t : ℝ) : ℝ :=
  exp (B^2*t) * t * (B^2*h + B*τ)

private lemma accumulate {B h τ t : ℝ} (hB : 0 < B) (hh : 0 < h)
    (hτ : 0 < τ) (ht : 0 ≤ t) :
    (1+τ*B^2)*budget B h τ t + τ*(B^2*h+B*τ) ≤ budget B h τ (t+τ) := by
  have hp : 0 ≤ budget B h τ t := by unfold budget; positivity
  calc
    _ ≤ exp (B^2*τ)*budget B h τ t + exp (B^2*(t+τ))*(τ*(B^2*h+B*τ)) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ hp
        rw [add_comm,mul_comm τ]
        exact add_one_le_exp _
      · exact le_mul_of_one_le_left (by positivity) (one_le_exp (by positivity))
    _ = _ := by
      unfold budget
      rw [show B^2*(t+τ) = B^2*t+B^2*τ by ring, exp_add]
      ring

theorem estimate {g : ℝ → ℝ} {T B h τ : ℝ} (hu : Solution g u)
    (hT : 0 < T) (hB : 0 < B) (reg : Regular u T B) (hh : 0 < h) (hτ : 0 < τ)
    (hcfl : 2 * τ * B ≤ h^2) (n : ℕ) (hn : n * τ ≤ T) (x : ℝ) :
    exp (-grid g h τ n x) ≤ B ∧
      |grid g h τ n x - w u (n * τ) x| ≤ budget B h τ (n*τ) := by
  induction n generalizing x with
  | zero =>
    have hz := reg.coeff 0 ⟨le_rfl,hT.le⟩ x
    simp [grid,w,hu.init,budget] at hz ⊢
    exact hz
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hn ⊢
    let t := (n : ℝ) * τ
    have ht : 0 ≤ t := by unfold t; positivity
    have htT : t ∈ Icc 0 T := ⟨ht,(le_add_of_nonneg_right hτ.le).trans hn⟩
    have hx := ih htT.2 x
    have hp := ih htT.2 (x+h)
    have hm := ih htT.2 (x-h)
    have hxder : Differentiable ℝ (w u t) ∧ Differentiable ℝ (deriv (w u t)) := by
      rcases ht.eq_or_lt with h0 | ht'
      · rw [← h0]
        exact ⟨reg.space, reg.space₂⟩
      · exact ⟨hu.space _ ht', hu.space₂ _ ht'⟩
    obtain ⟨y,hy,hxy⟩ := centered _ hxder.1 hxder.2 x h hh
    obtain ⟨s,hs,hts⟩ := time_increment hu t τ x ht hτ
    have hsT : s ∈ Icc 0 T := ⟨ht.trans hs.1.le,hs.2.le.trans hn⟩
    have hd := deviation hB hx.1 (reg.coeff t htT x) hx.2 (reg.bound t htT y)
      ((reg.spatial t htT y x).trans (mul_le_mul_of_nonneg_left hy hB.le))
      ((reg.temporal t htT s hsT x).trans
        (mul_le_mul_of_nonneg_left (show |s-t| ≤ τ by
          rw [abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2]) hB.le))
    have R := step hh hτ hcfl hx.1 hp.1 hm.1 hx.2 hp.2 hm.2 hxy hd
    rw [grid]
    refine ⟨R.1, ?_⟩
    rw [show w u (n*τ+τ) x = w u t x + τ * (exp (-w u s x)*curvature u s x)
      from by change w u (t+τ) x = _; linarith only [hts]]
    exact R.2.trans (accumulate hB hh hτ ht)

end LogDiffusion

theorem OMA.solution : type_of% @OMA.S_mo_395137_c2.main := by
  refine ⟨LogDiffusion.ill_posed, ?_⟩
  intro g u T B h τ hu hT hB reg hh hτ hcfl n hn x
  obtain ⟨h1,h2⟩ := LogDiffusion.estimate hu hT hB reg hh hτ hcfl n hn x
  refine ⟨h1,h2.trans ?_⟩
  unfold LogDiffusion.budget
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn
      (sq_nonneg B))) (by positivity)) (by positivity)

end
