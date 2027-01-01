import OMAStatements.S_mo_149436_c2

/-!
思路来自 MathOverflow 149436 中 Laurent 的移动坐标和 JCM 对最大值位置的观察。
下文直接证明反射比较和正则性，不调用解的存在性、光滑性或零点数定理。

在 v(t,x) = u(x-t,t) 中，漂移项消失。证明分两部分。

* 半轴反射比较用三次反应项控制截断边界，推出 v(t,·) 随 |x| 非增。
  再利用逐时衰减，将联合连续性提升为时间对空间上确界范数的连续性。
* 用整条实线上的最大值原理控制正向时间差商。先对原方程，再对线性化方程
  应用差商稳定性。两次都从初始剖面计算差商的初值极限，因此包括 t = 0 处的右导数。
-/

open Set Filter Topology Real BoundedContinuousFunction

noncomputable section
namespace Parabolic
abbrev E := ℝ →ᵇ ℝ
abbrev Path := ℝ → E
abbrev I := Ici (0 : ℝ)
abbrev C (v : Path) := ContinuousOn v I

def D2 (f : ℝ → ℝ) (x b : ℝ) : Prop :=
  ∃ d : ℝ → ℝ, (∀ y, HasDerivAt f (d y) y) ∧ HasDerivAt d b x

variable {f g : ℝ → ℝ} {a b x : ℝ}

lemma D2.sub (h : D2 f x a) (k : D2 g x b) : D2 (fun y => f y - g y) x (a-b) := by
  obtain ⟨d,hd,h'⟩ := h
  obtain ⟨e,he,k'⟩ := k
  exact ⟨_, fun y => (hd y).sub (he y), h'.sub k'⟩

lemma D2.mul (h : D2 f x a) (r : ℝ) : D2 (fun y => r*f y) x (r*a) := by
  obtain ⟨d,hd,h'⟩ := h
  exact ⟨_, fun y => (hd y).const_mul r, h'.const_mul r⟩

lemma D2.nonpos (h : D2 f x a) (hm : IsLocalMax f x) : a ≤ 0 := by
  obtain ⟨d,hd,h'⟩ := h
  have dz := hm.hasDerivAt_eq_zero (hd x)
  by_contra! ha
  have hdpos : ∀ᶠ y in 𝓝[>] x, 0 < d y := by
    filter_upwards [(h'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).eventually
      (lt_mem_nhds ha), self_mem_nhdsWithin] with y hy hxy
    rw [slope_def_field, dz, sub_zero] at hy
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hy
  obtain ⟨z,hz,hz'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp hdpos)
  obtain ⟨y,hy,hy'⟩ := ((show ∀ᶠ y in 𝓝 x, f y ≤ f x from hm).filter_mono
    nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT hz)).exists
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope f d hy'.1
    (continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt).continuousOn (fun y _ => hd y)
  have hdc : 0 < d c := hz' ⟨hc.1,hc.2.trans hy'.2⟩
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy)
    (sub_nonneg.mpr hy'.1.le))) (hc' ▸ hdc)

lemma left_sign {t d : ℝ} (ht : 0 < t) (hf : HasDerivAt f d t)
    (hm : ∀ s ∈ Icc 0 t, f s ≤ f t) : 0 ≤ d := by
  apply ge_of_tendsto hf.tendsto_slope_zero_left
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ht)] with h hh
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hh.2.le)
    (sub_nonpos.mpr (hm _ ⟨by linarith [hh.1], by linarith [hh.2]⟩))

lemma evle (v : E) (x : ℝ) : |v x| ≤ ‖v‖ := norm_coe_le_norm v x

/-- 经典形式 v_t = v_xx + F，只对 t > 0 作微分。 -/
def Law (v F : Path) : Prop :=
  ∀ t > 0, ∀ x, ∃ b, D2 (v t) x b ∧ HasDerivAt (fun s => v s x) (b + F t x) t

/- 空间上减去小量乘 x²，将正最大值限制在紧矩形内。-/
set_option maxHeartbeats 800000 in
lemma compare {v F : Path} (hv : C v) (hl : Law v F)
    {S : Set ℝ} (hs : IsClosed S) {m D T : ℝ} (hm : 0 ≤ m) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hi : ∀ x ∈ S, v 0 x ≤ m)
    (hf : ∀ t ∈ Icc 0 T, ∀ x ∈ S, 0 < v t x → S ∈ 𝓝 x ∧ F t x ≤ v t x + D)
    (y : ℝ) (hy : y ∈ S) : v T y ≤ exp (2*T) * (m+T*D) := by
  let w (t x : ℝ) := exp (-(2*t)) * v t x - t*D
  suffices w T y ≤ m by
    rw [← div_le_iff₀' (exp_pos _)]
    simpa only [w, exp_neg, sub_le_iff_le_add, div_eq_inv_mul] using this
  by_contra! bad
  obtain ⟨e,he,he'⟩ : ∃ e : ℝ, 0 < e ∧ m < w T y - e*(y^2+3*T) := by
    have h : Continuous (fun r : ℝ => w T y - r*(y^2+3*T)) := by fun_prop
    exact (eventually_mem_nhdsWithin.and ((h.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ)))).eventually
      (lt_mem_nhds (by simpa using bad : m < w T y - 0*(y^2+3*T))))).exists
  let H (p : ℝ × ℝ) := w p.1 p.2 - e*(p.2^2+3*p.1)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (hv.norm.mono (show Icc 0 T ⊆ I from fun _ h => h.1))
  let R := B/e + 1
  have bound (s : ℝ) (hs' : s ∈ Icc 0 T) (z : ℝ) (hz : m < H (s,z)) : z ∈ Icc (-R) R := by
    have b1 : ‖v s‖ ≤ B := hB (mem_image_of_mem _ hs')
    have b2 : exp (-(2*s)) * v s z ≤ B :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (evle _ _)) (exp_pos _).le).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (by linarith [hs'.1]))).trans b1)
    have b3 : z^2 ≤ B/e := by
      rw [le_div_iff₀ he]
      dsimp [H,w] at hz
      nlinarith [mul_nonneg hs'.1 hD, mul_nonneg he.le hs'.1]
    constructor <;> dsimp [R] <;> nlinarith [sq_nonneg (z-1),sq_nonneg (z+1)]
  let K := Icc 0 T ×ˢ (Icc (-R) R ∩ S)
  have hc : ContinuousOn H K := by
    have hvc : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) K :=
      (hv.comp continuousOn_fst (fun _ h => h.1.1)).eval continuousOn_snd
    exact ((((continuousOn_const.mul continuousOn_fst).neg.rexp.mul hvc).sub
      (continuousOn_fst.mul continuousOn_const)).sub (continuousOn_const.mul
        ((continuousOn_snd.pow 2).add (continuousOn_const.mul continuousOn_fst))))
  have hyK : (T,y) ∈ K := ⟨⟨hT,le_rfl⟩,bound T ⟨hT,le_rfl⟩ y he',hy⟩
  obtain ⟨⟨t,x⟩,⟨ht,_,hx⟩,hmax⟩ :=
    (show IsCompact K from isCompact_Icc.prod (isCompact_Icc.inter_right hs)).exists_isMaxOn ⟨_,hyK⟩ hc
  have hpos : m < H (t,x) := he'.trans_le (hmax hyK)
  have hall (s : ℝ) (hs' : s ∈ Icc 0 T) (z : ℝ) (hz : z ∈ S) : H (s,z) ≤ H (t,x) := by
    by_cases h : m < H (s,z)
    · exact hmax (show (s,z) ∈ K from ⟨hs',bound s hs' z h,hz⟩)
    · exact (not_lt.mp h).trans hpos.le
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with h|h
    · change 0 = t at h
      subst t
      simp [H,w] at hpos
      nlinarith [hi x hx, mul_nonneg he.le (sq_nonneg x)]
    exact h
  have hp : 0 < v t x := by
    apply pos_of_mul_pos_right (a := exp (-(2*t))) _ (exp_pos _).le
    dsimp [H,w] at hpos
    nlinarith [mul_nonneg ht0.le hD, mul_nonneg he.le (show 0 ≤ x^2+3*t by positivity)]
  obtain ⟨hsx,hfx⟩ := hf t ht x hx hp
  obtain ⟨b,hb,hd⟩ := hl t ht0 x
  have hxm : IsLocalMax (fun z => H (t,z)) x :=
    Filter.eventually_of_mem hsx (fun z hz => hall t ht z hz)
  have hq : D2 (fun z => e*(z^2+3*t)) x (e*2) := by
    refine D2.mul (a := 2) ?_ e
    refine ⟨fun z => 2*z, fun z => ?_, by simpa using (hasDerivAt_id' x).const_mul 2⟩
    simpa using ((hasDerivAt_id' z).pow 2).add_const (3*t)
  have hxb := (((hb.mul (exp (-(2*t)))).sub
    (show D2 (fun _ => t*D) x 0 from ⟨fun _ => 0, fun y => hasDerivAt_const y _, hasDerivAt_const x _⟩)).sub hq).nonpos hxm
  have htm := left_sign ht0
    (((((hasDerivAt_id' t).const_mul 2).neg.exp.mul hd).sub ((hasDerivAt_id' t).mul_const D)).sub
      ((((hasDerivAt_id' t).const_mul 3).const_add (x^2)).const_mul e))
    (fun s h => hall s ⟨h.1,h.2.trans ht.2⟩ x hx)
  have hd' := mul_le_of_le_one_left hD (show exp (-(2*t)) ≤ 1 from exp_le_one_iff.mpr (by linarith))
  simp only [Pi.neg_apply] at htm
  linarith only [hxb,htm,hd',he,mul_pos (exp_pos (-(2*t))) hp,
    mul_le_mul_of_nonneg_left hfx (exp_pos (-(2*t))).le]


variable {u v F G A : Path}

lemma Law.sub (h : Law v F) (k : Law u G) : Law (v-u) (F-G) := by
  intro t ht x
  obtain ⟨a,ha,ha'⟩ := h t ht x
  obtain ⟨b,hb,hb'⟩ := k t ht x
  refine ⟨a-b,ha.sub hb,?_⟩
  convert! ha'.sub hb' using 1
  change a-b+(F t x-G t x) = _
  ring

lemma Law.mul (h : Law v F) (c : ℝ) : Law (c • v) (c • F) := by
  intro t ht x
  obtain ⟨a,ha,ha'⟩ := h t ht x
  refine ⟨c*a,ha.mul c,?_⟩
  convert! ha'.const_mul c using 1
  exact (mul_add c a (F t x)).symm

lemma Law.shift (h : Law v F) {r : ℝ} (hr : 0 ≤ r) :
    Law (fun t => v (t+r)) (fun t => F (t+r)) := by
  intro t ht x
  obtain ⟨a,ha,ha'⟩ := h (t+r) (by linarith) x
  refine ⟨a,ha,?_⟩
  simpa only [Function.comp_def,mul_one] using
    (ha'.comp (h := fun s => s+r) t ((hasDerivAt_id' t).add_const r))

def Q (v : Path) (r : ℝ) : Path := fun t => r⁻¹ • (v (t+r) - v t)

lemma Law.diff (h : Law v F) {r : ℝ} (hr : 0 < r) : Law (Q v r) (Q F r) :=
  ((h.shift hr.le).sub h).mul _

lemma C.shift (h : C v) {r : ℝ} (hr : 0 ≤ r) : C (fun t => v (t+r)) :=
  h.comp (continuousOn_id.add continuousOn_const) (fun _ ht => add_nonneg ht hr)

lemma C.diff (h : C v) {r : ℝ} (hr : 0 < r) : C (Q v r) :=
  ((h.shift hr.le).sub h).const_smul r⁻¹

def Upper (A : Path) : Prop := ∀ t ≥ 0, ∀ x, A t x ≤ 1

lemma Law.est (hl : Law v F) (hv : C v) (ha : Upper A) {D T : ℝ} (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, ‖F t - A t * v t‖ ≤ D) :
    ‖v T‖ ≤ exp (2*T) * (‖v 0‖ + T*D) := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro y
  rw [Real.norm_eq_abs, abs_le]
  have oneSide (s : ℝ) (hs : |s| = 1) :
      s * v T y ≤ exp (2*T) * (‖v 0‖ + T*D) := by
    refine compare (v := s • v) (continuousOn_const.smul hv) (hl.mul s) isClosed_univ
      (norm_nonneg _) hD hT ?_ ?_ y trivial
    · intro x _
      change s*v 0 x ≤ _
      exact (le_abs_self _).trans (by rw [abs_mul,hs,one_mul]; exact evle _ _)
    intro t ht x _ hx
    refine ⟨univ_mem,?_⟩
    change 0 < s*v t x at hx
    change s*F t x ≤ s*v t x + D
    have aux : s*(F t x-A t x*v t x) ≤ D := by
      apply (le_abs_self _).trans
      rw [abs_mul, hs, one_mul]
      exact (evle (F t - A t * v t) x).trans (hf t ht)
    linarith only [aux, mul_le_of_le_one_left hx.le (ha _ ht.1 x)]
  constructor <;> linarith only [oneSide 1 (by norm_num), oneSide (-1) (by norm_num)]

abbrev R := 𝓝[>] (0 : ℝ)
abbrev J (t : ℝ) := R ×ˢ 𝓝[I] t

/-- 步长趋于 0⁺、时间趋于 t 时在空间上确界范数中联合收敛。 -/
def Joint (W : ℝ → Path) (v : Path) : Prop :=
  ∀ t ≥ 0, Tendsto (fun p : ℝ × ℝ => W p.1 p.2) (J t) (𝓝 (v t))

lemma fixed (hv : C v) : Joint (fun _ => v) v :=
  fun t ht => (hv t ht).tendsto.comp tendsto_snd

lemma add_step {t : ℝ} : Tendsto (fun p : ℝ × ℝ => p.2+p.1) (J t) (𝓝[I] t) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using ((tendsto_snd.mono_right nhdsWithin_le_nhds : Tendsto Prod.snd (J t) (𝓝 t)).add
      (tendsto_fst.mono_right nhdsWithin_le_nhds : Tendsto Prod.fst (J t) (𝓝 0)))
  filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0:ℝ))),
    tendsto_snd.eventually (self_mem_nhdsWithin (s := I))] with p hp ht
  exact add_nonneg ht (le_of_lt hp)

lemma shifted (hv : C v) : Joint (fun r t => v (t+r)) v :=
  fun t ht => (hv t ht).tendsto.comp add_step

variable {W Z : ℝ → Path}

lemma Joint.atTime (h : Joint W v) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun r => W r t) R (𝓝 (v t)) :=
  (h t ht).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin (show t ∈ I from ht)))

lemma Joint.unif (h : Joint W v) (hv : C v) (T : ℝ) : TendstoUniformlyOn W v R (Icc 0 T) := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro t ht
  have l := ((fixed hv t ht.1).prodMk_nhds (h t ht.1)).mono_right (nhds_le_uniformity _)
  exact l.mono_left (Filter.prod_mono le_rfl (nhdsWithin_mono _ (fun _ hx => hx.1)))

/-- 经典热方程解与源项的极限。这个定义使比较估计能传给时间导数，
而无需预先假定它有二阶空间导数。 -/
structure Heat (v F : Path) : Prop where
  cv : C v
  cf : C F
  approx : ∃ W Z : ℝ → Path, Joint W v ∧ Joint Z F ∧ ∀ r > 0, C (W r) ∧ Law (W r) (Z r)

lemma Law.heat (h : Law v F) (hv : C v) (hf : C F) : Heat v F :=
  ⟨hv,hf,fun _ => v,fun _ => F,fixed hv,fixed hf,fun _ _ => ⟨hv,h⟩⟩

lemma Heat.sub (h : Heat v F) (k : Heat u G) : Heat (v-u) (F-G) := by
  obtain ⟨W,Z,hw,hz,h'⟩ := h.approx
  obtain ⟨U,Y,hu,hy,k'⟩ := k.approx
  exact ⟨h.cv.sub k.cv,h.cf.sub k.cf,W-U,Z-Y,fun t ht => (hw t ht).sub (hu t ht),
    fun t ht => (hz t ht).sub (hy t ht), fun r hr =>
      ⟨(h' r hr).1.sub (k' r hr).1,(h' r hr).2.sub (k' r hr).2⟩⟩

lemma Heat.diff (h : Heat v F) {r : ℝ} (hr : 0 < r) : Heat (Q v r) (Q F r) := by
  obtain ⟨W,Z,hw,hz,h'⟩ := h.approx
  have q {U : ℝ → Path} {u : Path} (hu : Joint U u) : Joint (fun e => Q (U e) r) (Q u r) := by
    intro t ht
    have tt : Tendsto (fun p : ℝ × ℝ => (p.1,p.2+r)) (J t) (J (t+r)) :=
      tendsto_fst.prodMk (((continuousWithinAt_id.add continuousWithinAt_const).tendsto_nhdsWithin
        (s := I) (t := I) (fun _ hy => add_nonneg hy hr.le)).comp tendsto_snd)
    exact tendsto_const_nhds.smul (((hu _ (add_nonneg ht hr.le)).comp tt).sub (hu t ht))
  exact ⟨h.cv.diff hr,h.cf.diff hr,_,_,q hw,q hz,fun e he =>
    ⟨(h' e he).1.diff hr,(h' e he).2.diff hr⟩⟩

lemma Heat.est (h : Heat v F) (ca : C A) (ha : Upper A) {D T : ℝ} (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, ‖F t - A t * v t‖ ≤ D) :
    ‖v T‖ ≤ exp (2*T) * (‖v 0‖ + T*D) := by
  obtain ⟨W,Z,hw,hz,he⟩ := h.approx
  have hj : Joint (fun e t => Z e t - A t * W e t) (fun t => F t - A t * v t) :=
    fun t ht => (hz t ht).sub ((fixed ca t ht).mul (hw t ht))
  have hu := hj.unif (h.cf.sub (ca.mul h.cv)) T
  have hlim : Tendsto (fun e => exp (2*T) * (‖v 0‖ + T*(D+e))) R
      (𝓝 (exp (2*T) * (‖v 0‖ + T*D))) := by
    simpa using (show Continuous (fun e => exp (2*T) * (‖v 0‖ + T*(D+e))) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with e (he0 : 0 < e)
  apply le_of_tendsto_of_tendsto (hw.atTime hT).norm
    (tendsto_const_nhds.mul ((hw.atTime le_rfl).norm.add tendsto_const_nhds))
  filter_upwards [self_mem_nhdsWithin,Metric.tendstoUniformlyOn_iff.mp hu e he0] with r hr hdist
  apply (he r hr).2.est (he r hr).1 ha (by positivity) hT
  intro t ht
  exact (norm_le_norm_add_const_of_dist_le ((dist_comm _ _).trans_le (hdist t ht).le :
    dist (Z r t - A t * W r t) (F t - A t * v t) ≤ e)).trans (add_le_add (hf t ht) le_rfl)


lemma Heat.bound (h : Heat v F) (ca : C A) (ha : Upper A) {D T t : ℝ} (hD : 0 ≤ D)
    (ht : t ∈ Icc 0 T) (hf : ∀ s ∈ Icc 0 T, ‖F s - A s * v s‖ ≤ D) :
    ‖v t‖ ≤ exp (2*T) * (‖v 0‖ + T*D) := by
  have ht0 := ht.1
  exact (h.est ca ha hD ht.1 (fun s hs => hf s ⟨hs.1,hs.2.trans ht.2⟩)).trans
    (mul_le_mul (exp_le_exp.mpr (by linarith [ht.2]))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2 hD)) (by positivity) (exp_pos _).le)

def Lap (a b : E) := ∀ x, D2 a x (b x)

/- 以初始值加 t 倍的初始速度作比较函数。它的源项在零时刻与 F 一致，
所以解之差为 o(t)。-/
lemma Heat.start {b e : E} (h : Heat v F) (ha : Lap (v 0) b) (hb : Lap (b+F 0) e) :
    Tendsto (fun r => Q v r 0) R (𝓝 (b+F 0)) := by
  let d := b+F 0
  let p : Path := fun t => v 0 + t • d
  let G : Path := fun t => d - (b+t • e)
  have hp : Law p G := by
    intro t ht x
    obtain ⟨i,hi,hi'⟩ := ha x
    obtain ⟨j,hj,hj'⟩ := hb x
    refine ⟨b x + t*e x,⟨fun y => i y + t*j y, fun y => (hi y).add ((hj y).const_mul t),
      hi'.add (hj'.const_mul t)⟩,?_⟩
    change HasDerivAt (fun s => v 0 x + s * d x) (b x + t*e x + (d x - (b x+t*e x))) t
    simpa using ((hasDerivAt_id' t).mul_const (d x)).const_add (v 0 x)
  have cp : C p := continuousOn_const.add (continuousOn_id.smul continuousOn_const)
  have cg : C G := continuousOn_const.sub (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
  have k := h.sub (hp.heat cp cg)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let D := ε / 3
  have hd : 0 < D := by unfold D; positivity
  have h0 : (F-G) 0 = 0 := by simp [G,d]
  have hc : ∀ᶠ r in R, ∀ s ∈ Icc 0 r, ‖(F-G) s‖ < D := by
    have l := (k.cf 0 (show (0:ℝ) ≤ 0 from le_rfl)).tendsto.norm
    rw [h0,norm_zero] at l
    obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (l.eventually (gt_mem_nhds hd))
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr s hs
    exact hδ' ⟨hs.1,hs.2.trans_lt hr.2⟩
  have hxp : ∀ᶠ r in R, exp (2*r) < 2 :=
    ((show Continuous (fun r : ℝ => exp (2*r)) by fun_prop).continuousWithinAt
      (x := 0)).tendsto.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hc,hxp] with r (hr : 0 < r) h1 h2
  have aux := k.est (A := 0) continuousOn_const (fun _ _ _ => zero_le_one) hd.le hr.le
    (fun s hs => by simpa using (h1 s hs).le)
  have p0 : (v-p) 0 = 0 := by simp [p]
  rw [p0,norm_zero,zero_add] at aux
  rw [dist_eq_norm, show Q v r 0 - (b + F 0) = r⁻¹ • (v-p) r by
    change r⁻¹ • (v (0+r) - v 0) - d = r⁻¹ • (v r - (v 0 + r • d))
    rw [zero_add,← sub_sub (v r) (v 0) (r • d),smul_sub _ (v r - v 0),inv_smul_smul₀ hr.ne'],norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),inv_mul_lt_iff₀ hr]
  apply aux.trans_lt
  calc
    _ < 2 * (r*D) := mul_lt_mul_of_pos_right h2 (by positivity)
    _ < _ := by unfold D; nlinarith [mul_pos hr hε]

lemma limitPath (hc : ∀ r > 0, C (W r))
    (hu : ∀ T ≥ 0, UniformCauchySeqOn W R (Icc 0 T)) :
    ∃ w : Path, C w ∧ Joint W w := by
  let w : Path := fun t => limUnder R (fun r => W r t)
  have hw (T : ℝ) (ht : 0 ≤ T) : TendstoUniformlyOn W w R (Icc 0 T) := by
    apply (hu T ht).tendstoUniformlyOn_of_tendsto
    intro t h
    obtain ⟨l,hl⟩ := cauchy_map_iff_exists_tendsto.mp ((hu T ht).cauchy_map h)
    unfold w
    rw [hl.limUnder_eq]
    exact hl
  have aux (t : ℝ) (ht : 0 ≤ t) : 𝓝[I] t ≤ 𝓝[Icc 0 (t+1)] t :=
    nhdsWithin_le_of_mem (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show t < t+1 by linarith))] with s hs hs'
      exact ⟨hs,hs'.le⟩)
  have cont (T : ℝ) (ht : 0 ≤ T) : ContinuousOn w (Icc 0 T) :=
    (hw T ht).continuousOn (Filter.Eventually.frequently (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hc r hr).mono (fun _ h => h.1)))
  refine ⟨w,fun t ht => ((cont (t+1) (by change 0 ≤ t at ht; linarith) t
    ⟨ht,by linarith⟩).tendsto.mono_left (aux t ht)),?_⟩
  intro t ht
  have hT : 0 ≤ t+1 := by linarith
  have h' : TendstoUniformlyOn (fun p : ℝ × ℝ => W p.1) w (J t) (Icc 0 (t+1)) :=
    fun u hu' => tendsto_fst.eventually (hw _ hT u hu')
  exact h'.tendsto_comp (cont _ hT t ⟨ht,by linarith⟩) (tendsto_snd.mono_right (aux t ht))

lemma norm_close {a b : E} {M d : ℝ} (ha : ‖a‖ ≤ M) (h : dist a b < d) :
    ‖b‖ ≤ M+d :=
  (norm_le_norm_add_const_of_dist_le (dist_comm b a ▸ h.le : dist b a ≤ d)).trans
    (add_le_add ha le_rfl)


/- 对线性化方程用同一估计控制两种步长的差。-/
lemma stability {P B : ℝ → Path} {a b : Path} {d : E}
    (hp : Joint P a) (ha : C a) (hb : Joint B b) (cb : C b)
    (hi : Tendsto (fun r => W r 0) R (𝓝 d))
    (he : ∀ r > 0, C (P r) ∧ Upper (P r) ∧ Heat (W r) (P r * W r + B r)) :
    ∃ w : Path, C w ∧ Joint W w := by
  apply limitPath (fun r hr => (he r hr).2.2.cv)
  intro T ht
  have hu := hp.unif ha T
  have hv := hb.unif cb T
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (cb.norm.mono (show Icc 0 T ⊆ I from fun _ h => h.1))
  let L := |M|+1
  let N := exp (2*T) * ((‖d‖+1)+T*L)
  have hL : 0 ≤ L := by unfold L; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  have bound : ∀ᶠ r in R, ∀ t ∈ Icc 0 T, ‖W r t‖ ≤ N := by
    filter_upwards [self_mem_nhdsWithin,Metric.tendstoUniformlyOn_iff.mp hv 1 one_pos,
      (Metric.tendsto_nhds.mp hi 1 one_pos)] with r hr h1 h2 t hx
    obtain ⟨cr,ur,hr'⟩ := he r hr
    apply (hr'.bound cr ur hL hx ?_).trans
    · exact mul_le_mul_of_nonneg_left (add_le_add
        (norm_le_norm_add_const_of_dist_le h2.le) le_rfl) (exp_pos _).le
    intro s hs
    simp only [Pi.add_apply,Pi.mul_apply,add_sub_cancel_left]
    exact norm_close ((show ‖b s‖ ≤ M from hM (mem_image_of_mem _ hs)).trans
      (le_abs_self _)) (h1 s hs)
  intro U hU
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_uniformity_dist.mp hU
  obtain ⟨δ,hδ,hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ exp (2*T) * (δ+T*(δ*N+δ)) < ε := by
    have c : Continuous (fun z => exp (2*T)*(z+T*(z*N+z))) := by fun_prop
    exact (eventually_mem_nhdsWithin.and (c.continuousWithinAt (x := 0) (s := Ioi 0)
      |>.tendsto |>.eventually (gt_mem_nhds (by simpa using hε)))).exists
  have aux : ∀ᶠ p : ℝ × ℝ in R ×ˢ R, dist (W p.1 0) (W p.2 0) < δ :=
    ((hi.comp tendsto_fst).dist (hi.comp tendsto_snd)).eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0:ℝ))),
    tendsto_snd.eventually (self_mem_nhdsWithin (s := Ioi (0:ℝ))),tendsto_snd.eventually bound,
    hu.uniformCauchySeqOn _ (Metric.dist_mem_uniformity hδ),
    hv.uniformCauchySeqOn _ (Metric.dist_mem_uniformity hδ),aux] with p hr hs hNs hP hB h0 t hxt
  let r := p.1
  let s := p.2
  obtain ⟨cr,ur,hr'⟩ := he r hr
  have hk := hr'.sub (he s hs).2.2
  apply hε'
  change dist (W r t) (W s t) < ε
  rw [dist_eq_norm]
  rw [dist_eq_norm] at h0
  apply lt_of_le_of_lt _ hδ'
  apply (hk.bound cr ur (show 0 ≤ δ*N+δ by positivity) hxt ?_).trans
  · exact mul_le_mul_of_nonneg_left (add_le_add h0.le le_rfl) (exp_pos _).le
  intro y hy
  have cp : dist (P r y) (P s y) < δ := hP y hy
  have bp : dist (B r y) (B s y) < δ := hB y hy
  rw [dist_eq_norm] at cp bp
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
  rw [show P r y * W r y + B r y - (P s y * W s y + B s y) - P r y * (W r y-W s y) =
    (P r y-P s y)*W s y + (B r y-B s y) by ring]
  exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul cp.le (hNs y hy) (norm_nonneg _) hδ.le)) bp.le)

lemma Joint.deriv {w : Path} (h : Joint (Q v) w) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt v (w t) I t := by
  have hr : HasDerivWithinAt v (w t) (Ici t) t := by
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have hsub : Tendsto (fun y => y-t) (𝓝[>] t) R := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · simpa using ((show Continuous (fun y => y-t) by fun_prop).continuousWithinAt
          (x := t) (s := Ioi t)).tendsto
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact sub_pos.mpr (show t < y from hy)
    apply ((h.atTime ht).comp hsub).congr
    intro y
    change Q v (y-t) t = slope v t y
    simp only [Q,add_sub_cancel,slope_def_module]
  rcases ht.eq_or_lt with he|hp
  · subst t; exact hr
  have hl : Tendsto (slope v t) (𝓝[<] t) (𝓝 (w t)) := by
    have hsub : Tendsto (fun y => t-y) (𝓝[<] t) R := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · simpa using ((show Continuous (fun y => t-y) by fun_prop).continuousWithinAt
          (x := t) (s := Iio t)).tendsto
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact sub_pos.mpr (show y < t from hy)
    have hy : Tendsto id (𝓝[<] t) (𝓝[I] t) :=
      tendsto_id.mono_right (nhdsWithin_le_nhds.trans (nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hp)).ge)
    apply ((h t ht).comp (hsub.prodMk hy)).congr
    intro y
    change Q v (t-y) y = slope v t y
    rw [slope_comm,slope_def_module]
    simp [Q]
  exact (hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨hl,
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Ioi t)).mp
      (hasDerivWithinAt_Ioi_iff_Ici.mpr hr)⟩).hasDerivWithinAt


/- 多项式乘高斯函数及其各阶导数均有界。用对微分封闭的代数避免展开高阶导数。-/
def gauss (n : ℕ) : E :=
  (show ZeroAtInftyContinuousMap ℝ ℝ from
    ⟨⟨fun x => x^n * exp (-(x^2)), by fun_prop⟩, by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (exp_pos _)] using
        tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1) one_pos (n : ℝ)⟩).toBCF

inductive Nice : E → Prop
  | c (r : ℝ) : Nice (BoundedContinuousFunction.const ℝ r)
  | g (n : ℕ) : Nice (gauss n)
  | add {a b : E} : Nice a → Nice b → Nice (a+b)
  | sub {a b : E} : Nice a → Nice b → Nice (a-b)
  | mul {a b : E} : Nice a → Nice b → Nice (a*b)

lemma Nice.num (n : ℕ) : Nice (n : E) := by
  convert Nice.c (n : ℝ) using 1
  ext x
  simp

lemma Nice.der {a : E} (h : Nice a) : ∃ b : E, Nice b ∧ ∀ x, HasDerivAt a (b x) x := by
  induction h with
  | c r => exact ⟨_,Nice.c 0,fun x => hasDerivAt_const x r⟩
  | g n =>
    refine ⟨_,((Nice.c (n : ℝ)).mul (Nice.g (n-1))).sub ((Nice.c 2).mul (Nice.g (n+1))),?_⟩
    intro x
    change HasDerivAt (fun y => y^n * exp (-(y^2)))
      (n * (x^(n-1)*exp (-(x^2))) - 2*(x^(n+1)*exp (-(x^2)))) x
    convert! ((hasDerivAt_id' x).pow n).mul (((hasDerivAt_id' x).pow 2).neg.exp) using 1
    simp only [Pi.neg_apply,Pi.pow_apply]
    ring
  | add _ _ ia ib =>
    obtain ⟨_,na,ha⟩ := ia
    obtain ⟨_,nb,hb⟩ := ib
    exact ⟨_,na.add nb,fun x => (ha x).add (hb x)⟩
  | sub _ _ ia ib =>
    obtain ⟨_,na,ha⟩ := ia
    obtain ⟨_,nb,hb⟩ := ib
    exact ⟨_,na.sub nb,fun x => (ha x).sub (hb x)⟩
  | mul a b ia ib =>
    obtain ⟨_,na,ha⟩ := ia
    obtain ⟨_,nb,hb⟩ := ib
    exact ⟨_,(na.mul b).add (a.mul nb),fun x => (ha x).mul (hb x)⟩

lemma Nice.lap {a : E} (h : Nice a) : ∃ b : E, Nice b ∧ Lap a b := by
  obtain ⟨d,hd,hd'⟩ := h.der
  obtain ⟨e,he,he'⟩ := hd.der
  exact ⟨e,he,fun x => ⟨d,hd',he' x⟩⟩

lemma Heat.initial {d : E} (h : Heat v F) (hv : Nice (v 0)) (hf : Nice (F 0))
    (hd : Tendsto (fun r => Q v r 0) R (𝓝 d)) : Nice d := by
  obtain ⟨b,nb,hb⟩ := hv.lap
  obtain ⟨_,_,he⟩ := (nb.add hf).lap
  rw [tendsto_nhds_unique hd (h.start hb he)]
  exact nb.add hf

lemma Heat.difference {P B : ℝ → Path} {a b : Path} (h : Heat v F)
    (hv : Nice (v 0)) (hf : Nice (F 0))
    (hp : Joint P a) (ha : C a) (hb : Joint B b) (cb : C b)
    (he : ∀ r > 0, C (P r) ∧ Upper (P r) ∧ Q F r = P r * Q v r + B r) :
    ∃ w : Path, C w ∧ Joint (Q v) w ∧ Nice (w 0) := by
  obtain ⟨l,nl,hl⟩ := hv.lap
  obtain ⟨_,_,he'⟩ := (nl.add hf).lap
  obtain ⟨w,cw,hw⟩ := stability hp ha hb cb (h.start hl he') (by
    intro r hr
    obtain ⟨cr,ur,er⟩ := he r hr
    exact ⟨cr,ur,er ▸ h.diff hr⟩)
  exact ⟨w,cw,hw,h.initial hv hf (hw.atTime le_rfl)⟩

def react (a : E) : E := a * (a-2) * (1-a)
def coeff (a b : E) : E := 1 - ((a-1)^2 + (a-1)*(b-1) + (b-1)^2)

lemma coeff_le (a b : E) (x : ℝ) : coeff a b x ≤ 1 := by
  simp [coeff]
  nlinarith [sq_nonneg (a x-1),sq_nonneg (b x-1),sq_nonneg ((a x-1)+(b x-1))]

lemma C.coeffC (hv : C v) (hu : C u) : C (fun t => coeff (v t) (u t)) := by
  unfold coeff C
  exact continuousOn_const.sub ((((hv.sub continuousOn_const).pow 2).add
    ((hv.sub continuousOn_const).mul (hu.sub continuousOn_const))).add ((hu.sub continuousOn_const).pow 2))

lemma coeff_limit (hv : C v) : Joint (fun r t => coeff (v (t+r)) (v t))
    (fun t => coeff (v t) (v t)) := by
  intro t ht
  have a := (shifted hv t ht).sub (tendsto_const_nhds (x := (1:E)))
  have b := (fixed hv t ht).sub (tendsto_const_nhds (x := (1:E)))
  exact tendsto_const_nhds.sub (((a.pow 2).add (a.mul b)).add (b.pow 2))


lemma react_sub (a b : E) : react a - react b = coeff a b * (a-b) := by
  unfold react coeff
  ring

lemma C.reactC (h : C v) : C (fun t => react (v t)) :=
  (h.mul (h.sub continuousOn_const)).mul (continuousOn_const.sub h)

/- 第一次差商的系数是三次多项式的割线斜率。第二次取差商时，
线性化系数的变化形成额外的源项 B。-/
lemma regular (cv : C v) (h : Law v (fun t => react (v t))) (nv : Nice (v 0)) :
    ∃ w z : Path, C w ∧ C z ∧ Joint (Q v) w ∧ Joint (Q w) z := by
  let F : Path := fun t => react (v t)
  let A : Path := fun t => coeff (v t) (v t)
  let P : ℝ → Path := fun r t => coeff (v (t+r)) (v t)
  have ca : C A := cv.coeffC cv
  have ua : Upper A := fun _ _ => coeff_le _ _
  have n1 : Nice 1 := Nice.c 1
  have n2 : Nice 2 := by simpa using Nice.num 2
  have nf : Nice (F 0) := (nv.mul (nv.sub n2)).mul (n1.sub nv)
  have e1 (r : ℝ) (hr : 0 < r) :
      C (P r) ∧ Upper (P r) ∧ Q F r = P r * Q v r + (0 : Path) := by
    refine ⟨(cv.shift hr.le).coeffC cv,fun _ _ => coeff_le _ _,?_⟩
    rw [add_zero]
    funext t
    change r⁻¹ • (react (v (t+r)) - react (v t)) = coeff (v (t+r)) (v t) * _
    rw [react_sub]
    exact (mul_smul_comm _ _ _).symm
  obtain ⟨w,cw,jw,nw⟩ := (h.heat cv cv.reactC).difference nv nf (coeff_limit cv) ca
    (fixed (v := 0) continuousOn_const) continuousOn_const e1
  have hw : Heat w (A*w) := by
    refine ⟨cw,ca.mul cw,Q v, Q F,jw,?_,fun r hr => ⟨cv.diff hr,h.diff hr⟩⟩
    intro t ht
    apply ((coeff_limit cv t ht).mul (jw t ht)).congr'
    filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0:ℝ)))] with p hp
    rw [(e1 p.1 hp).2.2,add_zero]
    rfl
  have na : Nice (A 0) := by
    have nd := nv.sub n1
    have ns : Nice ((v 0-1)^2) := by rw [sq]; exact nd.mul nd
    exact n1.sub ((ns.add (nd.mul nd)).add ns)
  let B : ℝ → Path := fun r t => -3*(v (t+r)+v t-2)*Q v r t*w (t+r)
  let b : Path := fun t => -3*(v t+v t-2)*w t*w t
  have jb : Joint B b := by
    intro t ht
    exact (((tendsto_const_nhds (x := (-3:E))).mul (((shifted cv t ht).add
      (fixed cv t ht)).sub (tendsto_const_nhds (x := (2:E))))).mul (jw t ht)).mul (shifted cw t ht)
  have cb : C b :=
    ((continuousOn_const.mul ((cv.add cv).sub continuousOn_const)).mul cw).mul cw
  have e2 (r : ℝ) (_ : 0 < r) :
      C A ∧ Upper A ∧ Q (A*w) r = A * Q w r + B r := by
    refine ⟨ca,ua,?_⟩
    funext t
    ext x
    simp [Q, B, A, coeff]
    ring
  obtain ⟨z,cz,jz,_⟩ := hw.difference nw (na.mul nw) (fixed ca) ca jb cb e2
  exact ⟨w,z,cw,cz,jw,jz⟩


/- 关于任意中点作反射，在指向外侧的半轴上比较两解。-/
def line (a s : ℝ) : C(ℝ, ℝ) := ⟨fun x => a+s*x,by fun_prop⟩

def pull (v : Path) (a s : ℝ) : Path := fun t => (v t).compContinuous (line a s)

lemma Law.pullLaw (h : Law v F) (a s : ℝ) (hs : s^2 = 1) :
    Law (pull v a s) (pull F a s) := by
  intro t ht x
  obtain ⟨b,⟨d,hd,hd'⟩,h'⟩ := h t ht (a+s*x)
  refine ⟨b,⟨fun z => d (a+s*z)*s,?_,?_⟩,h'⟩
  · intro y
    change HasDerivAt (fun z => v t (a+s*z)) (d (a+s*y) * s) y
    simpa only [mul_one,Function.comp_def] using (hd (a+s*y)).comp (h := fun z => a+s*z) y
      (((hasDerivAt_id' y).const_mul s).const_add a)
  have hdd := (hd'.comp (h := fun z => a+s*z) x
    (((hasDerivAt_id' x).const_mul s).const_add a)).mul_const s
  simpa only [Function.comp_def,mul_one,mul_assoc,← sq,hs] using hdd

def PDE (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ t > 0, ∀ x, DifferentiableAt ℝ u (x, t) ∧
      DifferentiableAt ℝ (deriv (fun y => u (y, t))) x ∧
      deriv (deriv (fun y => u (y, t))) x + deriv (fun y => u (y, t)) x -
        deriv (fun s => u (x, s)) t = u (x, t) * (u (x, t) - 2) * (u (x, t) - 1)

lemma moving {u : ℝ × ℝ → ℝ} (hu : PDE u)
    (hv : ∀ t ≥ 0, ∀ x, v t x = u (x-t,t)) : Law v (fun t => react (v t)) := by
  intro t ht x
  let f (y : ℝ) := u (y,t)
  have dx (y : ℝ) : HasDerivAt f (deriv f y) y := by
    exact ((hu t ht y).1.hasFDerivAt.comp_hasDerivAt (f := fun z => (z,t)) y
      ((hasDerivAt_id' y).prodMk (hasDerivAt_const y t))).differentiableAt.hasDerivAt
  let y := x-t
  obtain ⟨dif,dd,eq⟩ := hu t ht y
  refine ⟨deriv (deriv f) y,⟨fun z => deriv f (z-t),?_,?_⟩,?_⟩
  · intro z
    have e : (v t : ℝ → ℝ) = fun w => f (w-t) := funext (hv t ht.le)
    rw [e]
    simpa only [Function.comp_def,mul_one] using (dx (z-t)).comp (h := fun w => w-t) z
      ((hasDerivAt_id' z).sub_const t)
  · simpa only [Function.comp_def,mul_one] using dd.hasDerivAt.comp (h := fun w => w-t) x
      ((hasDerivAt_id' x).sub_const t)
  let L := fderiv ℝ u (y,t)
  have ex : deriv f y = L (1,0) := (dif.hasFDerivAt.comp_hasDerivAt (f := fun z => (z,t)) y
      ((hasDerivAt_id' y).prodMk (hasDerivAt_const y t))).deriv
  have et : deriv (fun s => u (y,s)) t = L (0,1) := (dif.hasFDerivAt.comp_hasDerivAt
    (f := fun z => (y,z)) t ((hasDerivAt_const t y).prodMk (hasDerivAt_id' t))).deriv
  have ed : HasDerivAt (fun s => u (x-s,s)) (L (-1,1)) t :=
    dif.hasFDerivAt.comp_hasDerivAt (f := fun z => (x-z,z)) t
      (((hasDerivAt_id' t).const_sub x).prodMk (hasDerivAt_id' t))
  have el : L (-1,1) = L (0,1) - L (1,0) := by rw [← map_sub]; simp
  change deriv (deriv f) y + deriv f y - deriv (fun s => u (y,s)) t =
      u (y,t)*(u (y,t)-2)*(u (y,t)-1) at eq
  have ee : L (-1,1) = deriv (deriv f) y + react (v t) x := by
    rw [el,← ex,← et]
    change _ = _ + v t x*(v t x-2)*(1-v t x)
    rw [hv t ht.le]
    unfold y at *
    linarith only [eq]
  rw [← ee]
  exact ed.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds ht)
    (fun s hs => hv s (le_of_lt hs) x))


/- 比较两个解时，三次项可以免去对整条直线的一致有界性假设。
在 [0,M] 上用 (M-x) 截断。任何正的内部最大值都满足 (M-x) v ≤ 4。-/
lemma cubic_bound {w q b d G : ℝ} (hq : 0 < q) (hw : 0 < w) (h : 4 < q*w)
    (hg : 4*G ≤ 4*w-w^3) (ht : 2*w ≤ b+G)
    (hx : -1*w+q*d = 0) (hxx : -1*d + (-1*d+q*b) ≤ 0) : False := by
  have hb : q^2*b ≤ 2*w := by linarith only [mul_le_mul_of_nonneg_left hxx hq.le,hx]
  have hh : 16 < (q*w)^2 := by nlinarith
  linarith only [hb,mul_lt_mul_of_pos_right hh hw,hw,
    mul_le_mul_of_nonneg_left (show w^3 ≤ 4*b by linarith) (sq_nonneg q)]

abbrev JointCont (v : Path) := Continuous (fun p : ℝ × ℝ => v p.1 p.2)

set_option maxHeartbeats 600000 in
lemma halfCompare (hv : JointCont v) (hl : Law v F)
    (hi : ∀ x ≥ 0, v 0 x ≤ 0) (hz : ∀ t ≥ 0, v t 0 ≤ 0)
    (hf : ∀ t ≥ 0, ∀ x ≥ 0, 0 < v t x → 4*F t x ≤ 4*v t x-(v t x)^3)
    {T y : ℝ} (hT : 0 ≤ T) (hy : 0 ≤ y) : v T y ≤ 0 := by
  by_contra! bad
  let M := y+5/(exp (-(2*T))*v T y)
  have hym : y < M := lt_add_of_pos_right _ (by positivity)
  let H (p : ℝ × ℝ) := exp (-(2*p.1))*((M-p.2)*v p.1 p.2)
  have h4 : 4 < H (T,y) := by
    suffices H (T,y) = 5 by linarith
    dsimp [H,M]
    field_simp
    ring
  have hc : Continuous H := (continuous_const.mul continuous_fst).neg.rexp.mul
    ((continuous_const.sub continuous_snd).mul hv)
  have hmem : (T,y) ∈ Icc 0 T ×ˢ Icc 0 M := ⟨⟨hT,le_rfl⟩,hy,hym.le⟩
  obtain ⟨⟨t,x⟩,⟨ht,hx⟩,hm⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨_,hmem⟩ hc.continuousOn
  change t ∈ Icc 0 T at ht
  change x ∈ Icc 0 M at hx
  have hbig : 4 < exp (-(2*t))*((M-x)*v t x) := h4.trans_le (hm hmem)
  have hprod : 4 < (M-x)*v t x := by
    have hpos := pos_of_mul_pos_right (show 0 < exp (-(2*t))*((M-x)*v t x) by linarith)
      (exp_pos _).le
    exact hbig.trans_le (mul_le_of_le_one_left hpos.le (exp_le_one_iff.mpr (by linarith [ht.1])))
  have hw := pos_of_mul_pos_right (show 0 < (M-x)*v t x by linarith) (sub_nonneg.mpr hx.2)
  have hq := pos_of_mul_pos_left (show 0 < (M-x)*v t x by linarith) hw.le
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact (not_lt_of_ge (hi x hx.1)) hw)
  have hx' : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; exact (not_lt_of_ge (hz t ht.1)) hw)
  obtain ⟨b,⟨d,hd,hd'⟩,hdT⟩ := hl t ht' x
  have hxm : IsLocalMax (fun z => (M-z)*v t z) x := by
    filter_upwards [Icc_mem_nhds hx' (sub_pos.mp hq)] with z hz'
    exact le_of_mul_le_mul_left (hm (show (t,z) ∈ Icc 0 T ×ˢ Icc 0 M from ⟨ht,hz'⟩)) (exp_pos _)
  have hdx (z : ℝ) : HasDerivAt (fun z => (M-z)*v t z) (-1*v t z+(M-z)*d z) z :=
    ((hasDerivAt_id' z).const_sub M).mul (hd z)
  have hxx : D2 (fun z => (M-z)*v t z) x (-1*d x+(-1*d x+(M-x)*b)) :=
    ⟨_,hdx,((hd x).const_mul (-1)).add (((hasDerivAt_id' x).const_sub M).mul hd')⟩
  refine cubic_bound hq hw hprod (hf t ht.1 x hx.1 hw) ?_ (hxm.hasDerivAt_eq_zero (hdx x))
    (hxx.nonpos hxm)
  have htm := left_sign ht'
    ((((hasDerivAt_id' t).const_mul 2).neg.exp).mul (hdT.const_mul (M-x)))
    (fun s hs => hm (show (s,x) ∈ Icc 0 T ×ˢ Icc 0 M from ⟨⟨hs.1,hs.2.trans ht.2⟩,hx⟩))
  simp only [Pi.neg_apply] at htm
  apply le_of_mul_le_mul_left _ (mul_pos (exp_pos (-(2*t))) hq)
  linarith only [htm]

lemma JointCont.pullC (cv : JointCont v) (a s : ℝ) : JointCont (pull v a s) :=
  cv.comp (show Continuous (fun p : ℝ × ℝ => (p.1,a+s*p.2)) by fun_prop)

lemma reflection (cv : JointCont v) (h : Law v (fun t => react (v t)))
    (hi : ∀ x, v 0 x = 3*exp (-(x^2))) (a s : ℝ) (hs : s^2 = 1) (ha : 0 ≤ a*s)
    {T : ℝ} (hT : 0 ≤ T) {y : ℝ} (hy : 0 ≤ y) :
    v T (a+s*y) ≤ v T (a+(-s)*y) := by
  have hk := (h.pullLaw a s hs).sub (h.pullLaw a (-s) (by simpa using hs))
  have co := (cv.pullC a s).sub (cv.pullC a (-s))
  apply sub_nonpos.mp
  apply halfCompare co hk _ _ _ hT hy
  · intro x hx
    change v 0 (a+s*x) - v 0 (a+(-s)*x) ≤ 0
    rw [hi,hi,sub_nonpos]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
    nlinarith only [mul_nonneg ha hx]
  · intro t _
    change v t (a+s*0) - v t (a+(-s)*0) ≤ 0
    simp
  intro t _ x _ hp
  let z := v t (a+s*x)
  let w := v t (a+(-s)*x)
  change 4*(z*(z-2)*(1-z) - w*(w-2)*(1-w)) ≤ 4*(z-w)-(z-w)^3
  linarith only [mul_nonneg (sq_nonneg (z+w-2)) (show 0 ≤ z-w from hp.le)]

lemma radial (cv : JointCont v) (h : Law v (fun t => react (v t)))
    (hi : ∀ x, v 0 x = 3*exp (-(x^2))) {T : ℝ} (hT : 0 ≤ T) (x y : ℝ) (hxy : y^2 ≤ x^2) :
    v T x ≤ v T y := by
  rcases lt_trichotomy y x with hx|hx|hx
  · have ha : 0 ≤ (x+y)/2 * 1 := by nlinarith
    convert reflection cv h hi ((x+y)/2) 1 (by norm_num) ha hT
      (show 0 ≤ (x-y)/2 by linarith) using 2 <;> ring
  · exact hx ▸ le_rfl
  · have ha : 0 ≤ (x+y)/2 * (-1) := by nlinarith
    convert reflection cv h hi ((x+y)/2) (-1) (by norm_num) ha hT
      (show 0 ≤ (y-x)/2 by linarith) using 2 <;> ring


/- 反射比较给出剖面的径向单调性。由此逐时衰减就足以推出上确界范数连续性。-/
lemma continuity (cv : JointCont v)
    (dec : ∀ t ≥ 0, Tendsto (v t) atTop (𝓝 0))
    (mono : ∀ t ≥ 0, ∀ x y : ℝ, y^2 ≤ x^2 → v t x ≤ v t y) : C v := by
  have nn (t : ℝ) (ht : 0 ≤ t) (x : ℝ) : 0 ≤ v t x := by
    apply le_of_tendsto (dec t ht)
    filter_upwards [eventually_ge_atTop |x|] with y hy
    exact mono t ht y x (sq_le_sq.mpr (hy.trans (le_abs_self _)))
  intro t ht
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((dec t ht).eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))).exists
  have hc : Continuous (fun p : ℝ × ℝ => dist (v p.1 p.2) (v t p.2)) :=
    cv.dist ((v t).continuous.comp continuous_snd)
  have he : ∀ᶠ s in 𝓝 t, ∀ x ∈ Icc (-r) r, dist (v s x) (v t x) < ε/4 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x _
    exact (hc.continuousAt (x := (t,x))).tendsto.eventually (gt_mem_nhds (by
      simp only [dist_self]; positivity))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he] with s hs h
  apply lt_of_le_of_lt _ (show ε/2 < ε by linarith)
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  intro x
  by_cases hx : |x| ≤ r
  · exact (h x (abs_le.mp hx)).le.trans (by linarith)
  have hxr := sq_le_sq.mpr ((abs_of_nonneg hr).le.trans (le_of_not_ge hx))
  have hr'' := h r ⟨by linarith,le_rfl⟩
  rw [Real.dist_eq,abs_lt] at hr''
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [mono s hs x r hxr,mono t ht x r hxr,nn t ht x,nn s hs x]

lemma profiles (u : ℝ × ℝ → ℝ) (hu : ContinuousOn u (univ ×ˢ I))
    (dec : ∀ t ≥ 0, Tendsto (fun x => u (x,t)) (cocompact ℝ) (𝓝 0)) :
    ∃ v : Path, JointCont v ∧ (∀ t ≥ 0, ∀ x, v t x = u (x-t,t)) ∧
      ∀ t ≥ 0, Tendsto (v t) atTop (𝓝 0) := by
  let f (p : ℝ × ℝ) := u (p.2 - max p.1 0, max p.1 0)
  have cf : Continuous f :=
    hu.comp_continuous (f := fun p : ℝ × ℝ => (p.2 - max p.1 0, max p.1 0))
      (by fun_prop) (fun p => ⟨trivial,le_max_right p.1 (0:ℝ)⟩)
  have df (t : ℝ) : Tendsto (fun x => f (t,x)) (cocompact ℝ) (𝓝 0) :=
    (dec _ (le_max_right t 0)).comp (Homeomorph.subRight (max t 0)).isClosedEmbedding.tendsto_cocompact
  let v : Path := fun t =>
    (show ZeroAtInftyContinuousMap ℝ ℝ from
      ⟨⟨fun x => f (t,x),cf.comp (continuous_const.prodMk continuous_id)⟩,df t⟩).toBCF
  refine ⟨v,cf,?_,fun t _ => (df t).mono_left atTop_le_cocompact⟩
  intro t ht x
  change u (x - max t 0, max t 0) = _
  rw [max_eq_left ht]

lemma atOrigin {w : Path} (hw : Joint (Q v) w) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => v s 0) (w t 0) I t :=
  (evalCLM ℝ (0:ℝ) : E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hw.deriv ht)

lemma originCont (cv : C v) : ContinuousOn (fun s => v s 0) I :=
  (evalCLM ℝ (0:ℝ) : E →L[ℝ] ℝ).continuous.comp_continuousOn cv

end Parabolic

open Parabolic

theorem OMA.solution : type_of% @OMA.S_mo_149436_c2.main := by
  intro u cu decay init pde
  obtain ⟨v,cv,hv,dv⟩ := profiles u cu decay
  have h := moving pde hv
  have hi (x : ℝ) : v 0 x = 3*exp (-(x^2)) := by rw [hv 0 le_rfl,sub_zero,init]
  have mono := fun t (ht : 0 ≤ t) => radial cv h hi ht
  have vc := continuity cv dv mono
  have nv : Nice (v 0) := by
    have eq : v 0 = BoundedContinuousFunction.const ℝ 3 * gauss 0 := by
      ext x
      change v 0 x = 3 * (x^0 * exp (-(x^2)))
      rw [hi,pow_zero,one_mul]
    rw [eq]
    exact (Nice.c 3).mul (Nice.g 0)
  have maxAt (t : ℝ) (ht : 0 ≤ t) : IsGreatest (range (fun x => u (x,t))) (u (-t,t)) := by
    refine ⟨⟨-t,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    simpa only [hv t ht,add_sub_cancel_right,zero_sub] using
      mono t ht (x+t) 0 (by simpa using sq_nonneg (x+t))
  refine ⟨fun t ht => ⟨maxAt t ht,(maxAt t ht).csSup_eq⟩,?_⟩
  obtain ⟨w,z,cw,cz,jw,jz⟩ := regular vc h nv
  refine ⟨fun t => w t 0,fun t => z t 0,originCont cw,originCont cz,fun t ht =>
    ⟨(atOrigin jw t ht).congr_of_mem ?_ ht,atOrigin jz t ht⟩⟩
  intro s hs
  rw [hv s hs,zero_sub]
  exact (maxAt s hs).csSup_eq

