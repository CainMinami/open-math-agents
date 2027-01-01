import OMAStatements.S_mo_203822_c2

open MeasureTheory Set Filter Real
open scoped Topology

namespace OMA.S_mo_203822_c2

noncomputable section

private def g (y : ℝ) := exp (-(y ^ 2))
private def a : ℝ := 2 / √π
private lemma ap : 0 < a := by unfold a; positivity
private lemma gc : Continuous g := by unfold g; fun_prop
private lemma gp (y : ℝ) : 0 < g y := exp_pos _

private lemma ed (z : ℝ) : HasDerivAt erfc (-(a * g z)) z :=
  (((gc.integral_hasStrictDerivAt 0 z).hasDerivAt.const_mul a).const_sub 1)

private lemma ec : Continuous erfc :=
  continuous_iff_continuousAt.2 fun z => (ed z).continuousAt

private lemma ea : StrictAnti erfc := by
  apply strictAnti_of_deriv_neg
  intro z
  rw [(ed z).deriv]
  exact neg_neg_of_pos (mul_pos ap (gp z))

private lemma elimTop : Tendsto erfc atTop (𝓝 0) := by
  have gi : Integrable g := by
    unfold g
    simpa using (integrable_exp_neg_mul_sq (b := (1:ℝ)) one_pos)
  have h := intervalIntegral_tendsto_integral_Ioi 0 gi.integrableOn
    (tendsto_id (α := ℝ) (x := atTop))
  have val : (∫ x in Ioi (0:ℝ), g x) = √π / 2 := by
    simpa [g] using integral_gaussian_Ioi (1:ℝ)
  rw [val] at h
  have he : (1:ℝ) - a * (√π / 2) = 0 := by
    unfold a
    have : 0 < √π := by positivity
    field_simp
    ring
  rw [← he]
  exact (h.const_mul a).const_sub 1

private lemma ep (z : ℝ) : 0 < erfc z := by
  have h : 0 ≤ erfc (z+1) :=
    le_of_tendsto elimTop ((eventually_ge_atTop (z+1)).mono fun _ hx => ea.antitone hx)
  exact h.trans_lt (ea (by linarith : z < z+1))

private lemma en (z : ℝ) : erfc (-z) = 2 - erfc z := by
  have h := intervalIntegral.integral_comp_neg g (a := (0:ℝ)) (b := z)
  simp only [neg_zero, show (fun x => g (-x)) = g from by ext x; simp [g]] at h
  rw [intervalIntegral.integral_symm 0 (-z)] at h
  change 1 - a * (∫ x in (0:ℝ)..-z, g x) = 2 - (1 - a * (∫ x in (0:ℝ)..z, g x))
  rw [h]
  ring

private def avg (x b : ℝ) := (1/2:ℝ) * erfc (x+b) + (1/2:ℝ) * erfc (x-b)

private lemma avg_pos (x b : ℝ) : 0 < avg x b :=
  add_pos (mul_pos (by norm_num) (ep _)) (mul_pos (by norm_num) (ep _))

private lemma avg_neg (x b : ℝ) : avg (-x) b = 2 - avg x b := by
  unfold avg
  rw [show -x+b = -(x-b) by ring, show -x-b = -(x+b) by ring, en, en]
  ring

private lemma avg_even (x b : ℝ) : avg x (-b) = avg x b := by
  simp [avg, sub_eq_add_neg, add_comm]

private lemma avg_zero (b : ℝ) : avg 0 b = 1 := by
  have := avg_neg 0 b
  rw [neg_zero] at this
  linarith

private lemma avg_x {x y : ℝ} (h : x ≤ y) (b : ℝ) : avg y b ≤ avg x b := by
  unfold avg
  exact add_le_add (mul_le_mul_of_nonneg_left (ea.antitone (by linarith)) (by norm_num))
    (mul_le_mul_of_nonneg_left (ea.antitone (by linarith)) (by norm_num))

private lemma avg_b {x : ℝ} (hx : 0 ≤ x) : MonotoneOn (avg x) (Ici 0) := by
  have h (b : ℝ) : HasDerivAt (avg x)
      (1/2 * (-(a * g (x+b)) * 1) + 1/2 * (-(a * g (x-b)) * -1)) b := by
    exact (((ed (x+b)).comp b ((hasDerivAt_id' b).const_add x)).const_mul (1/2:ℝ)).add
      (((ed (x-b)).comp b ((hasDerivAt_id' b).const_sub x)).const_mul (1/2:ℝ))
  have hd : Differentiable ℝ (avg x) := fun b => (h b).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn
    hd.differentiableOn ?_
  intro b hb
  have hb' : 0 ≤ b := interior_subset hb
  rw [(h b).deriv]
  have hg : g (x+b) ≤ g (x-b) := exp_le_exp.mpr (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left hg ap.le]

private lemma keq (n d x b : ℝ) : kernel n d x b = avg (d*x) (d*b) ^ n := by
  simp only [kernel, avg, mul_add, mul_sub]

private lemma kp (n d x b : ℝ) : 0 < kernel n d x b := by
  rw [keq]
  exact rpow_pos_of_pos (avg_pos _ _) _

private lemma kc (n d : ℝ) :
    Continuous (fun z : ℝ × ℝ => kernel n d z.1 z.2) := by
  simp only [keq]
  apply Continuous.rpow_const
  · unfold avg
    have h₁ : Continuous (fun z : ℝ × ℝ => d*z.1 + d*z.2) := by fun_prop
    have h₂ : Continuous (fun z : ℝ × ℝ => d*z.1 - d*z.2) := by fun_prop
    exact (continuous_const.mul (ec.comp h₁)).add (continuous_const.mul (ec.comp h₂))
  · exact fun _ => Or.inl (avg_pos _ _).ne'

private lemma kzero (n d b : ℝ) : kernel n d 0 b = 1 := by
  rw [keq, mul_zero, avg_zero, one_rpow]

private lemma kineg (n d x b : ℝ) : kernel n d x (-b) = kernel n d x b := by
  rw [keq, keq, mul_neg, avg_even]

private lemma kabs (n d x b : ℝ) : kernel n d x |b| = kernel n d x b := by
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, kineg]

/- 把半径 x 缩小并增大位移 b 时，核函数的变化方向由 n*d 的符号决定。
这也涵盖了 p < 1 时负指数反转次序的情况。 -/
private lemma korder {x y b c n d : ℝ} (hx : 0 ≤ y) (hxy : y ≤ x) (hb : 0 ≤ b)
    (hbc : b ≤ c) :
    (0 ≤ n*d → kernel n d x b ≤ kernel n d y c) ∧
    (n*d ≤ 0 → kernel n d y c ≤ kernel n d x b) := by
  rw [keq, keq]
  have base (v : ℝ) (hv : 0 ≤ v) : avg (v*x) (v*b) ≤ avg (v*y) (v*c) :=
    (avg_x (mul_le_mul_of_nonneg_left hxy hv) _).trans
      (avg_b (mul_nonneg hv hx) (mul_nonneg hv hb)
        (mul_nonneg hv (hb.trans hbc)) (mul_le_mul_of_nonneg_left hbc hv))
  rcases lt_trichotomy 0 d with hd|hd|hd
  · exact ⟨fun hn => rpow_le_rpow (avg_pos _ _).le (base d hd.le)
        (nonneg_of_mul_nonneg_left hn hd),
      fun hn => rpow_le_rpow_of_nonpos (avg_pos _ _) (base d hd.le)
        (nonpos_of_mul_nonpos_left hn hd)⟩
  · subst d; simp
  · have h := base (-d) (by linarith)
    simp only [neg_mul, avg_even, avg_neg] at h
    have h' : avg (d*y) (d*c) ≤ avg (d*x) (d*b) := by linarith
    exact ⟨fun hn => rpow_le_rpow_of_nonpos (avg_pos _ _) h'
        (nonpos_of_mul_nonpos_left (by rw [mul_neg]; linarith) (neg_pos.mpr hd)),
      fun hn => rpow_le_rpow (avg_pos _ _).le h'
        (nonneg_of_mul_nonneg_left (by rw [mul_neg]; linarith) (neg_pos.mpr hd))⟩

private lemma ic (n d b : ℝ) : Continuous (fun x => kernel n d x b * x) :=
  ((kc n d).comp (continuous_id.prodMk continuous_const)).mul continuous_id

private lemma jc (n d : ℝ) : Continuous (fun z : ℝ × ℝ => J n d z.1 z.2) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z : ℝ × ℝ => fun x => kernel n d x z.2 * x) ?_ continuous_fst
  exact ((kc n d).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).mul
    continuous_snd

private lemma jt (n d b : ℝ) : StrictMonoOn (fun t => J n d t b) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (((jc n d).comp (continuous_id.prodMk (continuous_const (y := b)))).continuousOn) ?_
  intro t ht
  rw [interior_Ici] at ht
  change 0 < deriv (fun z => ∫ x in (0:ℝ)..z, kernel n d x b * x) t
  rw [Continuous.deriv_integral _ (ic n d b)]
  exact mul_pos (kp _ _ _ _) ht

variable {n d x b c t u B m p R s : ℝ}

private lemma jb (ht : 0 ≤ t) (hb : 0 ≤ b) (hbc : b ≤ c) :
    (0 ≤ n*d → J n d t b ≤ J n d t c) ∧ (n*d ≤ 0 → J n d t c ≤ J n d t b) := by
  constructor
  · intro h
    refine intervalIntegral.integral_mono_on ht ((ic _ _ _).intervalIntegrable _ _)
      ((ic _ _ _).intervalIntegrable _ _) ?_
    exact fun _ hx => mul_le_mul_of_nonneg_right ((korder hx.1 le_rfl hb hbc).1 h) hx.1
  · intro h
    refine intervalIntegral.integral_mono_on ht ((ic _ _ _).intervalIntegrable _ _)
      ((ic _ _ _).intervalIntegrable _ _) ?_
    exact fun _ hx => mul_le_mul_of_nonneg_right ((korder hx.1 le_rfl hb hbc).2 h) hx.1

private lemma jt_le (n d b : ℝ) (ht : 0 ≤ t) (hu : t ≤ u) : J n d t b ≤ J n d u b :=
  (jt n d b).monotoneOn ht (ht.trans hu) hu

private lemma jtwo (h : n*d ≤ 0) (hb : 0 ≤ b) : 1 < J n d 2 b := by
  calc
    (1:ℝ) < ∫ x in (0:ℝ)..2, x := by rw [integral_id]; norm_num
    _ ≤ J n d 2 b := by
      refine intervalIntegral.integral_mono_on (by norm_num) (continuous_id.intervalIntegrable _ _)
        ((ic _ _ _).intervalIntegrable _ _) ?_
      intro x hx
      have hk := (korder (le_refl (0:ℝ)) hx.1 hb le_rfl).2 h
      rw [kzero] at hk
      exact le_mul_of_one_le_left hx.1 hk

private lemma avg_top (x : ℝ) : Tendsto (avg x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun b : ℝ => x+b) atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
  have h2 : Tendsto (fun b : ℝ => b-x) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_id.atTop_add tendsto_const_nhds
  have h := ((elimTop.comp h1).const_mul (1/2:ℝ)).add
    (((elimTop.comp h2).const_sub 2).const_mul (1/2:ℝ))
  norm_num [Function.comp_def] at h
  have ha : avg x = fun b => 1/2 * erfc (x+b) + 1/2 * (2 - erfc (b-x)) := by
    ext b
    unfold avg
    rw [← en, neg_sub]
  rw [ha]
  simpa using h

private lemma ktop (n x : ℝ) (hd : d ≠ 0) (hB : B ≠ 0) :
    Tendsto (fun t => kernel n d x (|B| * t)) atTop (𝓝 1) := by
  have hpos : 0 < |d| * |B| := mul_pos (abs_pos.mpr hd) (abs_pos.mpr hB)
  have h : Tendsto (fun t : ℝ => |d| * |B| * t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hpos).mpr tendsto_id
  have ha (t : ℝ) : avg (d*x) (d*(|B| * t)) = avg (d*x) (|d| * |B| * t) := by
    rw [← mul_assoc]
    rcases le_total 0 d with hd'|hd'
    · rw [abs_of_nonneg hd']
    · rw [abs_of_nonpos hd', neg_mul, neg_mul, avg_even]
  simp only [keq, ha]
  simpa only [Function.comp_def, one_rpow] using
    ((avg_top (d*x)).comp h).rpow_const (p := n) (Or.inl one_ne_zero)

private def H (n d B t : ℝ) := J n d t (|B| * t)
private def hit (n d B : ℝ) := {t : ℝ | 0 ≤ t ∧ 1 ≤ H n d B t}

private lemma hc (n d B : ℝ) : Continuous (H n d B) := by
  have h : Continuous (fun t : ℝ => (t, |B| * t)) := by fun_prop
  unfold H
  simpa only [Function.comp_def] using (jc n d).comp h

private lemma hzero (n d B : ℝ) : H n d B 0 = 0 := by simp [H, J]

private lemma hmono (h : 0 ≤ n*d ∨ B = 0) : StrictMonoOn (H n d B) (Ici 0) := by
  intro t ht u hu htu
  change 0 ≤ t at ht
  change 0 ≤ u at hu
  unfold H
  refine ((jt n d _) ht hu htu).trans_le ?_
  rcases h with h|rfl
  · exact (jb hu (mul_nonneg (abs_nonneg B) ht)
      (mul_le_mul_of_nonneg_left htu.le (abs_nonneg B))).1 h
  · simp

private lemma h_exists (hd : d ≠ 0) (hB : B ≠ 0) : (hit n d B).Nonempty := by
  rcases le_total (n*d) 0 with h|h
  · exact ⟨2, by norm_num, (jtwo h (by positivity : 0 ≤ |B| * 2)).le⟩
  obtain ⟨t, ht, hk⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((ktop n 2 hd hB).eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1)))).exists
  have ht0 : 0 ≤ t := by linarith
  refine ⟨t, ht0, ?_⟩
  apply le_trans _ (jt_le n d (|B| * t) (by norm_num : (0:ℝ) ≤ 2) ht)
  calc
    (1:ℝ) = ∫ x in (0:ℝ)..2, 1/2 * x := by
      rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
    _ ≤ J n d 2 (|B| * t) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
        ((ic _ _ _).intervalIntegrable _ _) ?_
      intro x hx
      have hb : 0 ≤ |B| * t := by positivity
      exact mul_le_mul_of_nonneg_right (le_trans (le_of_lt hk)
        ((korder hx.1 hx.2 hb le_rfl).1 h)) hx.1

/- H 从 0 出发。由闭性和介值定理，非空上水平集的下确界恰好给出首次命中。
取倒数即得该符号下模最大的解。 -/
private lemma first (hne : (hit n d B).Nonempty) :
    0 < sInf (hit n d B) ∧ H n d B (sInf (hit n d B)) = 1 := by
  have hb : BddBelow (hit n d B) := ⟨0, fun _ ht => ht.1⟩
  have hcl : IsClosed (hit n d B) := isClosed_Ici.inter (isClosed_le continuous_const (hc _ _ _))
  obtain ⟨ht, ht'⟩ := hcl.csInf_mem hne hb
  refine ⟨ht.lt_of_ne (fun he => ?_), le_antisymm ?_ ht'⟩
  · rw [← he, hzero] at ht'; norm_num at ht'
  · by_contra! h
    obtain ⟨u, hu, he⟩ := intermediate_value_Ico ht (hc n d B).continuousOn
      (show (1:ℝ) ∈ Ico (H n d B 0) _ from ⟨by rw [hzero]; norm_num, h⟩)
    exact hu.2.not_ge (csInf_le hb (show u ∈ hit n d B from ⟨hu.1, he.ge⟩))

private lemma mag_iff : 0 < magnitude n d B ↔ (hit n d B).Nonempty := by
  change 0 < (sInf (hit n d B))⁻¹ ↔ _
  constructor
  · intro hp
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, Real.sInf_empty, inv_zero] at hp
    exact lt_irrefl _ hp
  · exact fun h => inv_pos.mpr (first h).1

private lemma mag_root (h : 0 < magnitude n d B) :
    H n d B (magnitude n d B)⁻¹ = 1 := by
  change H n d B ((sInf (hit n d B))⁻¹)⁻¹ = 1
  rw [inv_inv]
  exact (first (mag_iff.mp h)).2

private lemma mag_le (ht : 0 < t) (h : 1 ≤ H n d B t) : t⁻¹ ≤ magnitude n d B := by
  have hh : t ∈ hit n d B := ⟨ht.le, h⟩
  have hb : BddBelow (hit n d B) := ⟨0, fun _ hu => hu.1⟩
  exact (inv_le_inv₀ ht (first (show (hit n d B).Nonempty from ⟨t, hh⟩)).1).mpr
    (csInf_le hb hh)

private lemma mag_max (hp : 0 < m) (h : H n d B m⁻¹ = 1) : m ≤ magnitude n d B := by
  simpa only [inv_inv] using mag_le (inv_pos.mpr hp) h.ge

private lemma mag_eq (ho : 0 ≤ n*d ∨ B = 0) (hp : 0 < m) (h : H n d B m⁻¹ = 1) :
    m = magnitude n d B := by
  have hmag := hp.trans_le (mag_max hp h)
  exact inv_injective ((hmono ho).injOn (inv_pos.mpr hp).le (inv_pos.mpr hmag).le
    (h.trans (mag_root hmag).symm))

private lemma mag_ex (hd : d ≠ 0) :
    0 < magnitude n d B ↔ B ≠ 0 ∨ ∃ T : ℝ, 0 < T ∧ 1 < J n d T 0 := by
  rw [mag_iff]
  by_cases hB : B = 0
  · subst B
    simp only [ne_eq, not_true_eq_false, false_or]
    constructor
    · rintro ⟨t, ht, hh⟩
      simp only [H, abs_zero, zero_mul] at hh
      exact ⟨t+1, by linarith, hh.trans_lt ((jt n d 0) ht
        (show 0 ≤ t+1 by linarith) (by linarith))⟩
    · rintro ⟨t, ht, hh⟩
      exact ⟨t, ht.le, by simpa [H] using hh.le⟩
  · exact iff_of_true (h_exists hd hB) (Or.inl hB)

private lemma mag_lb (h : n*d ≤ 0) (B : ℝ) : 1/2 ≤ magnitude n d B := by
  rw [one_div]
  exact mag_le (by norm_num) (jtwo h (by positivity : 0 ≤ |B| * 2)).le

private lemma root_bound (h : n*d ≤ 0) (he : H n d B t = 1) : t < 2 := by
  by_contra! ht
  have ht0 : 0 ≤ t := by linarith
  have hgt := (jtwo h (by positivity : 0 ≤ |B| * t)).trans_le
    (jt_le n d (|B| * t) (by norm_num) ht)
  exact (ne_of_gt hgt) he

/- 若位移效应与上限效应相反，分别在矩形的两个角估计 J。
连续性保证任一非根都会被某个有理端点区间剔除。 -/
private lemma boxes (ht : 0 < t) (ho : n*d ≤ 0) :
    H n d B t = 1 ↔ survives n d B t := by
  constructor
  · intro he l r hl hlt htr
    have hlb := mul_nonneg (abs_nonneg B) hl
    have htb := mul_nonneg (abs_nonneg B) ht.le
    constructor
    · exact ((jt_le n d _ hl hlt.le).trans
        ((jb ht.le htb (mul_le_mul_of_nonneg_left htr.le (abs_nonneg B))).2 ho)).trans he.le
    · exact he.ge.trans (((jb ht.le hlb (mul_le_mul_of_nonneg_left hlt.le
        (abs_nonneg B))).2 ho).trans (jt_le n d _ ht.le htr.le))
  · intro hs
    let f : ℝ × ℝ → ℝ := fun z => J n d z.1 (|B| * z.2)
    have hz : Continuous (fun z : ℝ × ℝ => (z.1, |B| * z.2)) := by fun_prop
    have hf : Continuous f := by simpa only [Function.comp_def, f] using (jc n d).comp hz
    change f (t,t) = 1
    by_contra hne
    obtain ⟨δ, hδ, hh⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := (t,t)))
      _ (abs_pos.mpr (sub_ne_zero.mpr hne))
    obtain ⟨l, hl, hlt⟩ := exists_rat_btwn (max_lt ht (sub_lt_self t hδ))
    obtain ⟨r, htr, hr⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
    have dl : dist (l:ℝ) t < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(max_lt_iff.mp hl).2]
    have dr : dist (r:ℝ) t < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    obtain ⟨h1,h2⟩ := hs l r (max_lt_iff.mp hl).1.le hlt htr
    change f (l,r) ≤ 1 at h1
    change 1 ≤ f (r,l) at h2
    rcases lt_or_gt_of_ne hne with h|h
    · have hu := hh (x := ((r:ℝ),(l:ℝ))) (by rw [Prod.dist_eq]; exact max_lt dr dl)
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr h), abs_lt] at hu
      linarith
    · have hu := hh (x := ((l:ℝ),(r:ℝ))) (by rw [Prod.dist_eq]; exact max_lt dl dr)
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h), abs_lt] at hu
      linarith

private lemma scpos (h : 1 < R*p) : 0 < scale p R :=
  Real.sqrt_pos.2 (mul_pos two_pos (sub_pos.mpr h))

/- 在原积分中令 x = m*u，两个 m 因子恰好消去方程左边的平方。 -/
private lemma scaled (hn : 1 < R*p) (hs : s = 1 ∨ s = -1) (hp : 0 < m) (B : ℝ) :
    Solves p R B (s*m) ↔ H (p-1) (s/scale p R) B m⁻¹ = 1 := by
  let n := p-1
  let d := s/scale p R
  let f := fun x : ℝ => kernel n d x (|B| * m⁻¹) * x
  have hsc := scpos hn
  have ht : 0 < m⁻¹ := by positivity
  have hs0 : s ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  have hsq : (s*m)^2 = m^2 := by rcases hs with rfl|rfl <;> ring
  have harg (x : ℝ) : x / (scale p R * (s*m)) = d * (x*m⁻¹) := by
    unfold d
    rcases hs with rfl|rfl <;> field_simp
  have haux (x : ℝ) :
      ((1/2:ℝ) * erfc ((x+B)/(scale p R * (s*m))) +
        1/2 * erfc ((x-B)/(scale p R * (s*m)))) ^ (p-1) * x = m * f (x*m⁻¹) := by
    unfold f
    rw [show |B| * m⁻¹ = |B*m⁻¹| by rw [abs_mul, abs_of_pos ht], kabs]
    unfold kernel n
    rw [harg, harg, add_mul, sub_mul]
    field_simp
  have hi := intervalIntegral.integral_comp_mul_right (a := (0:ℝ)) (b := 1) f ht.ne'
  rw [zero_mul, one_mul, inv_inv, smul_eq_mul] at hi
  unfold Solves
  simp only [ne_eq, mul_ne_zero hs0 hp.ne', not_false_eq_true, true_and, hsq, haux,
    intervalIntegral.integral_const_mul, hi]
  change m ^ 2 = m * (m * H n d B m⁻¹) ↔ H n d B m⁻¹ = 1
  rw [← mul_assoc, ← sq]
  exact ⟨fun he => mul_left_cancel₀ (pow_ne_zero 2 hp.ne') (he.symm.trans (mul_one _).symm),
    fun he => by rw [he, mul_one]⟩

private lemma mag_nn (n d B : ℝ) : 0 ≤ magnitude n d B := by
  by_cases h : (hit n d B).Nonempty
  · exact (mag_iff.mpr h).le
  · change 0 ≤ (sInf (hit n d B))⁻¹
    simp [not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]

private lemma jlim (n d u v : ℝ) :
    Tendsto (fun B : ℝ => J n d u (|B| * v)) (𝓝 0) (𝓝 (J n d u 0)) := by
  have hz : Continuous (fun B : ℝ => (u, |B| * v)) := by fun_prop
  have h : Continuous (fun B : ℝ => J n d u (|B| * v)) := by
    simpa only [Function.comp_def] using (jc n d).comp hz
  simpa using (h.tendsto 0)

/- 在 B = 0 的解两侧选测试点。若该符号下无解，任意正数均可用作上界。
对于非单调的分支，用所有根都满足的 1/m < 2 控制位移。 -/
private lemma upper {v : ℝ} (hv : magnitude n d 0 < v) :
    ∀ᶠ B : ℝ in 𝓝 0, ∀ m : ℝ, 0 < m → H n d B m⁻¹ = 1 → m < v := by
  have hv0 := (mag_nn n d 0).trans_lt hv
  have hv' := inv_pos.mpr hv0
  have hj : J n d v⁻¹ 0 < 1 := by
    by_contra! he
    have hm := mag_le (n := n) (d := d) (B := 0) hv' (by simpa [H] using he)
    rw [inv_inv] at hm
    exact hv.not_ge hm
  filter_upwards [(jlim n d v⁻¹ v⁻¹).eventually (gt_mem_nhds hj)] with B hB
  intro m hp he
  by_contra! hm
  have hmv := (inv_le_inv₀ hp hv0).mpr hm
  have ht := inv_pos.mpr hp
  unfold H at he
  have h₁ := he.ge.trans (jt_le n d _ ht.le hmv)
  rcases le_total 0 (n*d) with h|h
  · exact (not_le.mpr hB) (h₁.trans ((jb hv'.le (mul_nonneg (abs_nonneg B) ht.le)
      (mul_le_mul_of_nonneg_left hmv (abs_nonneg B))).1 h))
  · exact hj.not_ge (h₁.trans ((jb hv'.le le_rfl (mul_nonneg (abs_nonneg B) ht.le)).2 h))

private lemma lower {v : ℝ} (hv : v < magnitude n d 0) :
    ∀ᶠ B : ℝ in 𝓝 0, ∀ m : ℝ, 0 < m → H n d B m⁻¹ = 1 → v < m := by
  by_cases hv0 : 0 < v
  · have hv' := inv_pos.mpr hv0
    have hmag := hv0.trans hv
    have hj : 1 < J n d v⁻¹ 0 := by
      have he := mag_root hmag
      simp only [H, abs_zero, zero_mul] at he
      exact he.ge.trans_lt ((jt n d 0) (inv_pos.mpr hmag).le hv'.le
        ((inv_lt_inv₀ hmag hv0).mpr hv))
    filter_upwards [(jlim n d v⁻¹ 2).eventually (lt_mem_nhds hj)] with B hB
    intro m hp he
    by_contra! hm
    have hmv := (inv_le_inv₀ hv0 hp).mpr hm
    have ht := inv_pos.mpr hp
    have h₁ := (jt_le n d (|B| * m⁻¹) hv'.le hmv).trans he.le
    rcases le_total 0 (n*d) with h|h
    · exact hj.not_ge (((jb hv'.le le_rfl (mul_nonneg (abs_nonneg B) ht.le)).1 h).trans h₁)
    · exact (not_le.mpr hB) (((jb hv'.le (mul_nonneg (abs_nonneg B) ht.le)
        (mul_le_mul_of_nonneg_left (root_bound h he).le (abs_nonneg B))).2 h).trans h₁)
  · exact Eventually.of_forall fun _ _ hp _ => (le_of_not_gt hv0).trans_lt hp

/- 大 p 的估计。无位移时用全半轴上的指数界，有位移时只需有界区间上的界。 -/

private lemma e_exp (hx : 0 ≤ x) : erfc x ≤ exp (-(a*x)) := by
  let f := fun z : ℝ => erfc z - exp (-(a*z))
  have fd (z : ℝ) : HasDerivAt f (a * (exp (-(a*z)) - g z)) z := by
    have h := (ed z).sub (((hasDerivAt_id' z).const_mul a).neg.exp)
    rw [show a * (exp (-(a*z)) - g z) = -(a*g z) - exp (-(a*z)) * -(a*1) by ring]
    exact h
  have diff : Differentiable ℝ f := fun z => (fd z).differentiableAt
  apply sub_nonpos.mp
  change f x ≤ 0
  rcases le_total x a with h|h
  · have hm : AntitoneOn f (Icc 0 a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) diff.continuous.continuousOn
        diff.differentiableOn ?_
      intro z hz
      obtain ⟨hz0, hza⟩ := (show z ∈ Icc 0 a from interior_subset hz)
      rw [(fd z).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos ap.le (sub_nonpos.mpr
        (exp_le_exp.mpr (by nlinarith)))
    have h0 : f 0 = 0 := by simp [f, erfc]
    exact (hm ⟨le_rfl, ap.le⟩ ⟨hx, h⟩ hx).trans h0.le
  · have hm : MonotoneOn f (Ici a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) diff.continuous.continuousOn
        diff.differentiableOn ?_
      intro z hz
      have hz' : a ≤ z := interior_subset hz
      have hz0 := ap.le.trans hz'
      rw [(fd z).deriv]
      exact mul_nonneg ap.le (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith)))
    have hl : Tendsto (fun z : ℝ => a*z) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos ap).mpr tendsto_id
    have hf : Tendsto f atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_zero, f] using
        elimTop.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp hl)
    exact ge_of_tendsto hf ((eventually_ge_atTop x).mono fun _ hz => hm h (h.trans hz) hz)

private def rate (t b : ℝ) := a * g (t+b)

private lemma rp (t b : ℝ) : 0 < rate t b := mul_pos ap (gp _)

private lemma deficit (hd : 0 < d) (hd1 : d ≤ 1) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hxt : x ≤ t) : rate t b * (d*x) ≤ 1 - avg (d*x) (d*b) := by
  have diff : Differentiable ℝ erfc := fun z => (ed z).differentiableAt
  have hbound : ∀ y ∈ interior (Icc (-(t+b)) (t+b)), deriv erfc y ≤ -(rate t b) := by
    intro y hy
    have hh : y ∈ Icc (-(t+b)) (t+b) := interior_subset hy
    rw [(ed y).deriv]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (sq_le_sq' hh.1 hh.2))) ap.le)
  have dx := mul_nonneg hd.le hx
  have db := mul_nonneg hd.le hb
  have dx' := (mul_le_of_le_one_left hx hd1).trans hxt
  have db' := mul_le_of_le_one_left hb hd1
  have h := (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le ec.continuousOn
    diff.differentiableOn hbound (d*b - d*x) ⟨by linarith, by linarith⟩ (d*x + d*b)
    ⟨by linarith, by linarith⟩ (by linarith)
  unfold avg
  rw [show d*x - d*b = -(d*b - d*x) by ring, en]
  linarith

private lemma exp_test (ht : 0 ≤ t)
    (hk : ∀ x ∈ Icc 0 t, kernel n d x b ≤ exp (-x)) : J n d t b < 1 := by
  let F := fun x : ℝ => (-x-1) * exp (-x)
  have hf (x : ℝ) : HasDerivAt F (exp (-x) * x) x := by
    have h := (hasDerivAt_id' x).neg
    rw [show exp (-x) * x = -1 * exp (-x) + (-x-1) * (exp (-x) * -1) by ring]
    exact (h.sub_const 1).mul h.exp
  have hi : Continuous (fun x : ℝ => exp (-x) * x) := by fun_prop
  calc
    J n d t b ≤ ∫ x in (0:ℝ)..t, exp (-x) * x := by
      refine intervalIntegral.integral_mono_on ht ((ic _ _ _).intervalIntegrable _ _)
        (hi.intervalIntegrable _ _) (fun x hx => mul_le_mul_of_nonneg_right (hk x hx) hx.1)
    _ = F t - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hf x) (hi.intervalIntegrable _ _)
    _ < 1 := by
      simp only [F, neg_zero, exp_zero, mul_one]
      linarith [mul_neg_of_neg_of_pos (show -t-1 < 0 by linarith) (exp_pos (-t))]

private lemma exp_compare {k : ℝ} (hx : 0 ≤ x) (hn : 0 ≤ n) (h : 1 ≤ n*d*k)
    (ha : avg (d*x) (d*b) ≤ exp (-(k*(d*x)))) :
    kernel n d x b ≤ exp (-x) := by
  rw [keq]
  apply le_trans (Real.rpow_le_rpow (avg_pos _ _).le ha hn)
  rw [← Real.exp_mul, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right h hx]

private lemma j_small (ht : 0 < t) (hb : 0 ≤ b) (hd : 0 < d) (hd1 : d ≤ 1)
    (hn : 0 ≤ n) (h : 1 ≤ n*d*rate t b) : J n d t b < 1 := by
  apply exp_test ht.le
  intro x hx
  apply exp_compare hx.1 hn h
  linarith [deficit hd hd1 hb hx.1 hx.2, add_one_le_exp (-(rate t b * (d*x)))]

private lemma j_large (ht : 0 < t) (hb : 0 ≤ b) (hd : 0 < d) (hd1 : d ≤ 1)
    (hn : 1 ≤ n) (h : 4 ≤ n*d*(rate t b * t^3)) : 1 < J n (-d) t b := by
  have hn' : 0 ≤ n := by linarith
  calc
    (1:ℝ) < ∫ x in (0:ℝ)..t, n*d*rate t b * x^2 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      linarith
    _ ≤ J n (-d) t b := by
      refine intervalIntegral.integral_mono_on ht.le
        ((show Continuous (fun x : ℝ => n*d*rate t b * x^2) by fun_prop).intervalIntegrable _ _)
        ((ic _ _ _).intervalIntegrable _ _) ?_
      intro x hx
      have hp := deficit hd hd1 hb hx.1 hx.2
      have hz : 0 ≤ 1 - avg (d*x) (d*b) :=
        (mul_nonneg (rp t b).le (mul_nonneg hd.le hx.1)).trans hp
      have hk : n*d*rate t b * x ≤ kernel n (-d) x b := by
        rw [keq, neg_mul, neg_mul, avg_even, avg_neg, show 2 - avg (d*x) (d*b) =
          1 + (1 - avg (d*x) (d*b)) by ring]
        refine le_trans ?_ (one_add_mul_self_le_rpow_one_add (by linarith) hn)
        linarith [mul_le_mul_of_nonneg_left hp hn']
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hk hx.1

/- 对任意固定 k > 0，(p-1)*k / scale 趋于无穷。 -/
private lemma growth (hR : 0 < R) {k : ℝ} (hk : 0 < k) (C : ℝ) :
    ∀ᶠ p : ℝ in atTop, C ≤ (p-1)*(1/scale p R)*k := by
  let L := C/k
  have hlim : Tendsto (fun p : ℝ => R*p) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hR).mpr tendsto_id
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop (8*R*L^2),
    hlim.eventually_gt_atTop 1] with p hp hpl hr
  have hp' : 0 < p := by linarith
  have hsc := scpos hr
  have hs : scale p R ^ 2 = 2*(R*p-1) :=
    Real.sq_sqrt (by linarith)
  have hsq : (L * scale p R)^2 ≤ (p/2)^2 := by
    rw [mul_pow, hs]
    nlinarith only [mul_le_mul_of_nonneg_right hpl hp'.le, sq_nonneg L]
  have hle : L * scale p R ≤ p/2 := by
    by_contra! hgt
    nlinarith
  rw [← div_le_iff₀ hk, ← mul_div_assoc, mul_one, le_div_iff₀ hsc]
  exact hle.trans (by linarith)

private lemma pos_exists (h : 1 < R*p) (B : ℝ) (hn : 0 ≤ p-1)
    (hlarge : 1 ≤ (p-1)*(1/scale p R)*a) :
    (∃ m : ℝ, 0 < m ∧ Solves p R B m) ↔ B ≠ 0 := by
  have hd := one_div_pos.mpr (scpos h)
  constructor
  · rintro ⟨m, hp, hm⟩ rfl
    have he := (scaled h (Or.inl rfl) hp 0).mp (by simpa using hm)
    simp only [H, abs_zero, zero_mul] at he
    have hlt : J (p-1) (1/scale p R) m⁻¹ 0 < 1 := by
      apply exp_test (inv_pos.mpr hp).le
      intro x hx
      apply exp_compare hx.1 hn hlarge
      rw [mul_zero, avg, add_zero, sub_zero]
      linarith [e_exp (mul_nonneg hd.le hx.1)]
    exact hlt.ne he
  · intro hB
    have hmag : 0 < magnitude (p-1) (1/scale p R) B :=
      (mag_ex hd.ne').mpr (Or.inl hB)
    exact ⟨_, hmag, by simpa using (scaled h (Or.inl rfl) hmag B).mpr (mag_root hmag)⟩

private lemma large_p (hR : 0 < R) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℝ in atTop, 1 < R*p ∧
      ((∃ m : ℝ, 0 < m ∧ Solves p R B m) ↔ B ≠ 0) ∧
      ∀ m : ℝ, 0 < m →
      (Solves p R B m → m < ε) ∧ (Solves p R B (-m) → ε⁻¹ < m) := by
  have hlim : Tendsto (fun p : ℝ => R*p) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hR).mpr tendsto_id
  have hε' := inv_pos.mpr hε
  filter_upwards [eventually_ge_atTop (2:ℝ), hlim.eventually_ge_atTop 2,
    growth hR ap 1, growth hR (rp ε⁻¹ (|B| * ε⁻¹)) 1,
    growth hR (mul_pos (rp ε (|B| * 2)) (pow_pos hε 3)) 4] with p hp hr ha h1 h2
  have hr' : 1 < R*p := by linarith
  have hn : 1 ≤ p-1 := by linarith
  have hn' : 0 ≤ p-1 := by linarith
  have hd := one_div_pos.mpr (scpos hr')
  have hd1 : 1/scale p R ≤ 1 := by
    apply (div_le_one (scpos hr')).mpr
    rw [scale, Real.one_le_sqrt]
    linarith
  refine ⟨hr', pos_exists hr' B hn' ha, ?_⟩
  intro m hm
  have ht := inv_pos.mpr hm
  constructor
  · intro hsol
    have he := (scaled hr' (Or.inl rfl) hm B).mp (by simpa using hsol)
    have hj := j_small hε' (by positivity : 0 ≤ |B| * ε⁻¹) hd hd1 hn' h1
    by_contra! hge
    have hmo := hmono (B := B) (Or.inl (mul_nonneg hn' hd.le))
    exact hj.not_ge (he.ge.trans (hmo.monotoneOn ht.le hε'.le
      ((inv_le_inv₀ hm hε).mpr hge)))
  · intro hsol
    have he := (scaled hr' (Or.inr rfl) hm B).mp (by simpa using hsol)
    rw [neg_div] at he
    have ho := mul_nonpos_of_nonneg_of_nonpos hn' (neg_nonpos.mpr hd.le)
    have hb := root_bound ho he
    have hj := j_large hε (by positivity : 0 ≤ |B| * 2) hd hd1 hn h2
    apply (inv_lt_comm₀ hε hm).mpr
    by_contra! hge
    exact hj.not_ge (((jb hε.le (mul_nonneg (abs_nonneg B) ht.le)
      (mul_le_mul_of_nonneg_left hb.le (abs_nonneg B))).2 ho).trans
        ((jt_le _ _ _ hε.le hge).trans he.le))

end

end OMA.S_mo_203822_c2

open OMA.S_mo_203822_c2

theorem OMA.solution : type_of% @OMA.S_mo_203822_c2.main := by
  constructor
  · intro p R hr s hs
    let n := p-1
    let d := s/scale p R
    have hd : d ≠ 0 := div_ne_zero (by rcases hs with rfl|rfl <;> norm_num) (scpos hr).ne'
    constructor
    · intro B
      refine ⟨mag_ex hd, fun h => mag_lb h B, fun h => (scaled hr hs h B).mpr (mag_root h), ?_⟩
      intro m hp
      rw [scaled hr hs hp B]
      by_cases h : 0 ≤ n*d ∨ B = 0
      · rw [if_pos h]
        exact ⟨fun he => ⟨mag_max hp he, mag_eq h hp he⟩,
          fun he => by rw [he.2]; exact mag_root (hp.trans_le he.1)⟩
      · rw [if_neg h]
        have ho : n*d ≤ 0 := le_of_not_ge (fun h' => h (Or.inl h'))
        have hb := boxes (B := B) (inv_pos.mpr hp) ho
        exact ⟨fun he => ⟨mag_max hp he, hb.mp he⟩, fun he => hb.mpr he.2⟩
    · intro ε hε
      filter_upwards [lower (sub_lt_self (magnitude n d 0) hε),
        upper (lt_add_of_pos_right (magnitude n d 0) hε)] with B hl hu
      intro m hp hsol
      have he := (scaled hr hs hp B).mp hsol
      rw [abs_lt]
      exact ⟨by linarith only [hl m hp he], by linarith only [hu m hp he]⟩
  · exact fun _ B hR _ hε => large_p hR B hε

