import OMAStatements.S_mo_349306_c2
open MeasureTheory Set Filter Topology
open OMA.S_mo_349306_c2
namespace SuperArea
noncomputable section

/- 在 0 < u < 1, 0 < v < 1-u 上，Eval 同时记录两层可积性和积分值。
这使每一次积分线性变换都有可积性依据。 -/
abbrev Fn := ℝ → ℝ → ℝ
def row (f : Fn) (u : ℝ) := ∫ v in Ioo 0 (1-u), f u v
def weight (s t r : ℝ) : Fn :=
  fun u v => u ^ (s-1) * v ^ (t-1) * (1-u-v) ^ (r-1)

structure Eval (f : Fn) (b : ℝ) : Prop where
  inner : ∀ u ∈ Ioo (0:ℝ) 1, IntegrableOn (f u) (Ioo 0 (1-u))
  outer : IntegrableOn (row f) (Ioo 0 1)
  value : (∫ u in Ioo 0 1, row f u) = b

variable {f g : Fn} {b c : ℝ}

lemma Eval.congr (h : Eval f b)
    (e : ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) (1-u), f u v = g u v) :
    Eval g b := by
  have he : EqOn (row f) (row g) (Ioo 0 1) :=
    fun u hu => setIntegral_congr_fun measurableSet_Ioo (e u hu)
  exact ⟨fun u hu => (h.inner u hu).congr_fun (e u hu) measurableSet_Ioo,
    h.outer.congr_fun he measurableSet_Ioo,
    (setIntegral_congr_fun measurableSet_Ioo he).symm.trans h.value⟩

lemma Eval.add (h : Eval f b) (l : Eval g c) :
    Eval (fun u v => f u v + g u v) (b+c) := by
  have e : EqOn (fun u => row f u + row g u) (row (fun u v => f u v + g u v)) (Ioo 0 1) :=
    fun u hu => (integral_add (h.inner u hu) (l.inner u hu)).symm
  refine ⟨fun u hu => (h.inner u hu).add (l.inner u hu),
    (h.outer.add l.outer).congr_fun e measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo e, integral_add h.outer l.outer, h.value, l.value]

lemma Eval.mul (h : Eval f b) (k : ℝ) :
    Eval (fun u v => k * f u v) (k*b) := by
  have e : row (fun u v => k * f u v) = fun u => k * row f u := by
    ext u
    exact integral_const_mul _ _
  refine ⟨fun u hu => (h.inner u hu).const_mul k, ?_, ?_⟩
  · rw [e]
    exact h.outer.const_mul k
  · rw [e, integral_const_mul, h.value]


lemma beta_scaled {s t a : ℝ} (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) :
    (∫ u in Ioo (0:ℝ) a, u ^ (s-1) * (a-u) ^ (t-1)) =
      a ^ (s+t-1) * beta s t := by
  have h := Complex.betaIntegral_scaled (s:ℂ) (t:ℂ) ha
  rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_cpow ha.le]
  unfold beta
  push_cast at h ⊢
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  push_cast
  rfl

lemma beta_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : 0 < beta s t :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos hs) (Real.Gamma_pos_of_pos ht))
    (Real.Gamma_pos_of_pos (add_pos hs ht))

lemma base {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    Eval (weight s t r) (initial s t r) := by
  have e : ∀ u ∈ Ioo (0:ℝ) 1, row (weight s t r) u =
      beta t r * (u^(s-1) * (1-u)^(t+r-1)) := by
    intro u hu
    unfold row weight
    simp_rw [mul_assoc, integral_const_mul, beta_scaled ht hr (sub_pos.mpr hu.2)]
    ring
  have val : (∫ u in Ioo (0:ℝ) 1, row (weight s t r) u) = initial s t r := by
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun u => beta t r *
      (u^(s-1) * (1-u)^(t+r-1))) e, integral_const_mul, beta_scaled hs (add_pos ht hr) zero_lt_one,
      Real.one_rpow, one_mul]
    rfl
  refine ⟨?_, ?_, val⟩
  · intro u hu
    by_contra hn
    have h := e u hu
    unfold row at h
    rw [integral_undef hn] at h
    exact (mul_pos (beta_pos ht hr) (mul_pos (Real.rpow_pos_of_pos hu.1 _)
      (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _))).ne h
  · by_contra hn
    rw [integral_undef hn] at val
    exact (mul_pos (beta_pos ht hr) (beta_pos hs (add_pos ht hr))).ne val

lemma dominated {F : ℕ → Fn} {I : ℕ → ℝ} (h : ∀ n, Eval (F n) (I n))
    (l : Eval g b)
    (le : ∀ n, ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) (1-u), ‖F n u v‖ ≤ g u v)
    (lim : ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) (1-u),
      Tendsto (fun n => F n u v) atTop (𝓝 (f u v))) :
    Tendsto I atTop (𝓝 (∫ u in Ioo (0:ℝ) 1, row f u)) := by
  have eq : I = fun n => ∫ u in Ioo (0:ℝ) 1, row (F n) u := funext fun n => (h n).value.symm
  rw [eq]
  refine tendsto_integral_of_dominated_convergence (row g)
    (fun n => (h n).outer.aestronglyMeasurable) l.outer ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact norm_integral_le_of_norm_le (l.inner u hu)
      ((ae_restrict_mem measurableSet_Ioo).mono fun v hv => le n u hu v hv)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact tendsto_integral_of_dominated_convergence (g u)
      (fun n => ((h n).inner u hu).aestronglyMeasurable) (l.inner u hu)
      (fun n => (ae_restrict_mem measurableSet_Ioo).mono fun v hv => le n u hu v hv)
      ((ae_restrict_mem measurableSet_Ioo).mono fun v hv => lim u hu v hv)


/- Rep f F 表示 F(s,t,r) 是 f 关于 Dirichlet 权重的矩。
单项式相乘使三个参数平移，故多项式的平方可以用矩算子复合来计算。 -/
def Rep (f : Fn) (F : Moments) : Prop :=
  ∀ s t r : ℝ, 0 < s → 0 < t → 0 < r →
    Eval (fun u v => weight s t r u v * f u v) (F s t r)

variable {F G : Moments}

lemma rep_one : Rep (fun _ _ => 1) initial := by
  intro s t r hs ht hr
  simpa only [mul_one] using base hs ht hr

lemma Rep.add (hf : Rep f F) (hg : Rep g G) :
    Rep (fun u v => f u v + g u v) (fun s t r => F s t r + G s t r) := by
  intro s t r hs ht hr
  simp_rw [mul_add]
  exact (hf s t r hs ht hr).add (hg s t r hs ht hr)

lemma Rep.step {p : Fn} {P : Moments} (hf : Rep f F) (hg : Rep g G)
    (hp : Rep p P) (d : ℝ) :
    Rep (fun u v => f u v + (g u v - p u v)/d)
        (fun s t r => F s t r + (G s t r - P s t r)/d) := by
  intro s t r hs ht hr
  have h := (hf s t r hs ht hr).add
    (((hg s t r hs ht hr).add ((hp s t r hs ht hr).mul (-1))).mul d⁻¹)
  dsimp only
  rw [show F s t r + (G s t r - P s t r)/d =
    F s t r + d⁻¹ * (G s t r + -1 * P s t r) by ring]
  apply h.congr
  intros
  ring

def mon (q : Term) : Fn :=
  fun u v => q.c * (u^q.i * v^q.j * (1-u-v)^q.k)

def Good (q : Term) : Prop := 0 ≤ q.c ∧ 0 ≤ q.i ∧ 0 ≤ q.j ∧ 0 ≤ q.k

lemma shift_weight {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    x^(a+b-1) = x^(a-1) * x^b := by
  rw [← Real.rpow_add hx]
  congr 1
  ring

lemma Rep.shift (hf : Rep f F) {q : Term} (hq : Good q) :
    Rep (fun u v => mon q u v * f u v) (q.shift F) := by
  intro s t r hs ht hr
  have h := hf (s+q.i) (t+q.j) (r+q.k) (add_pos_of_pos_of_nonneg hs hq.2.1)
    (add_pos_of_pos_of_nonneg ht hq.2.2.1) (add_pos_of_pos_of_nonneg hr hq.2.2.2)
  apply (h.mul q.c).congr
  intro u hu v hv
  unfold weight mon
  rw [shift_weight hu.1, shift_weight hv.1, shift_weight (sub_pos.mpr hv.2)]
  ring

lemma Rep.square (hf : Rep f F) {q : Term} (hq : Good q) :
    Rep (fun u v => mon q u v ^ 2 * f u v) (q.square F) := by
  simp only [pow_two, mul_assoc]
  exact (hf.shift hq).shift hq


variable (X Y Z : Axis)

lemma kp (A : Axis) : 0 < A.k := mul_pos A.ha (inv_pos.mpr A.hm)
lemma dp (A : Axis) : 0 < A.d := lt_min (inv_pos.mpr A.hm) zero_lt_one
lemma ds (A : Axis) : 0 ≤ A.m⁻¹ - A.d := sub_nonneg.mpr (min_le_left _ _)
lemma dt (A : Axis) : 0 ≤ 1 - A.d := sub_nonneg.mpr (min_le_right _ _)
lemma g1 : Good (first X Y Z) :=
  ⟨(mul_pos (kp Y) (kp Z)).le, dt X, ds Y, ds Z⟩
lemma g2 : Good (second X Y Z) :=
  ⟨(mul_pos (kp X) (kp Z)).le, ds X, dt Y, ds Z⟩
lemma g3 : Good (third X Y Z) :=
  ⟨(mul_pos (kp X) (kp Y)).le, ds X, ds Y, dt Z⟩

def rad : Fn := fun u v =>
  mon (first X Y Z) u v ^ 2 + mon (second X Y Z) u v ^ 2 + mon (third X Y Z) u v ^ 2

def poly (d t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => poly d t n + (t - poly d t n ^ 2) / (2*d)

lemma rep_iter (n : ℕ) (hf : Rep f F) :
    Rep (fun u v => poly (bound X Y Z) (rad X Y Z u v) n * f u v) (iterate X Y Z n F) := by
  induction n generalizing f F with
  | zero =>
    intro s t r _ _ _
    simp only [poly, zero_mul, mul_zero, iterate, Pi.zero_apply]
    exact ⟨fun _ _ => integrable_zero _ _ _, by unfold row; simp [IntegrableOn], by simp [row]⟩
  | succ n ih =>
    have h := (ih hf).step (((hf.square (g1 X Y Z)).add (hf.square (g2 X Y Z))).add
      (hf.square (g3 X Y Z))) (ih (ih hf)) (2 * bound X Y Z)
    intro s t r hs ht hr
    apply (h s t r hs ht hr).congr
    intro u _ v _
    simp only [poly, rad]
    ring

lemma bp : 0 < bound X Y Z :=
  add_pos (add_pos (mul_pos (kp Y) (kp Z)) (mul_pos (kp X) (kp Z))) (mul_pos (kp X) (kp Y))


lemma mon_bounds {q : Term} (hq : Good q) {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) (1-u)) : 0 ≤ mon q u v ∧ mon q u v ≤ q.c := by
  obtain ⟨hc, hi, hj, hk⟩ := hq
  obtain ⟨hu, hu'⟩ := hu
  obtain ⟨hv, hv'⟩ := hv
  have hw := sub_pos.mpr hv'
  unfold mon
  constructor
  · positivity
  · apply mul_le_of_le_one_right hc
    exact mul_le_one₀ (mul_le_one₀ (Real.rpow_le_one hu.le hu'.le hi)
      (by positivity) (Real.rpow_le_one hv.le (by linarith) hj))
      (by positivity) (Real.rpow_le_one hw.le (by linarith) hk)

lemma rad_bounds {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) (1-u)) :
    0 ≤ rad X Y Z u v ∧ Real.sqrt (rad X Y Z u v) ≤ bound X Y Z := by
  obtain ⟨ha, ha'⟩ := mon_bounds (g1 X Y Z) hu hv
  obtain ⟨hb, hb'⟩ := mon_bounds (g2 X Y Z) hu hv
  obtain ⟨hc, hc'⟩ := mon_bounds (g3 X Y Z) hu hv
  unfold rad
  refine ⟨by positivity, le_trans ?_ (add_le_add (add_le_add ha' hb') hc')⟩
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg ha hc]⟩

section
variable {d t : ℝ}

lemma poly_bounds (hd : 0 < d) (ht : 0 ≤ t) (hb : Real.sqrt t ≤ d) (n : ℕ) :
    0 ≤ poly d t n ∧ poly d t n ≤ Real.sqrt t := by
  induction n with
  | zero => exact ⟨le_rfl, Real.sqrt_nonneg t⟩
  | succ n h =>
    rw [poly]
    have ht' := Real.sq_sqrt ht
    have h1 := h.1
    have h2 := h.2
    constructor
    · exact add_nonneg h1 (div_nonneg (by nlinarith) (by positivity))
    · rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 2*d-Real.sqrt t-poly d t n by linarith)]

lemma poly_limit (hd : 0 < d) (ht : 0 ≤ t) (hb : Real.sqrt t ≤ d) :
    Tendsto (poly d t) atTop (𝓝 (Real.sqrt t)) := by
  have hm : Monotone (poly d t) := by
    apply monotone_nat_of_le_succ
    intro n
    obtain ⟨h, h'⟩ := poly_bounds hd ht hb n
    rw [poly]
    exact le_add_of_nonneg_right (div_nonneg (by nlinarith [Real.sq_sqrt ht]) (by positivity))
  have hbdd : BddAbove (range (poly d t)) :=
    ⟨Real.sqrt t, by rintro _ ⟨n,rfl⟩; exact (poly_bounds hd ht hb n).2⟩
  let L := ⨆ n, poly d t n
  have hl : Tendsto (poly d t) atTop (𝓝 L) := tendsto_atTop_ciSup hm hbdd
  have hl' : Tendsto (fun n => poly d t (n+1)) atTop (𝓝 (L + (t-L^2)/(2*d))) := by
    simp only [poly]
    exact hl.add ((tendsto_const_nhds.sub (hl.pow 2)).div_const _)
  have e : L = L + (t-L^2)/(2*d) :=
    tendsto_nhds_unique (hl.comp (tendsto_add_atTop_nat 1)) hl'
  have he : (t-L^2)/(2*d) = 0 := by linarith
  have hsq : t = L^2 := sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (by positivity))
  have hl0 : 0 ≤ L := ge_of_tendsto hl (.of_forall fun n => (poly_bounds hd ht hb n).1)
  rwa [show Real.sqrt t = L by rw [hsq, Real.sqrt_sq hl0]]
end


def density : Fn := fun u v => weight X.d Y.d Z.d u v * Real.sqrt (rad X Y Z u v)

lemma evaluation : Tendsto (fun n => iterate X Y Z n initial X.d Y.d Z.d) atTop
    (𝓝 (∫ u in Ioo (0:ℝ) 1, row (density X Y Z) u)) := by
  have h := fun n => rep_iter X Y Z n rep_one X.d Y.d Z.d (dp X) (dp Y) (dp Z)
  simp only [mul_one] at h
  refine dominated h ((base (dp X) (dp Y) (dp Z)).mul (bound X Y Z)) ?_ ?_
  · intro n u hu v hv
    obtain ⟨ht, hb⟩ := rad_bounds X Y Z hu hv
    obtain ⟨hp, hp'⟩ := poly_bounds (bp X Y Z) ht hb n
    have hw : 0 ≤ weight X.d Y.d Z.d u v := by
      have := hu.1
      have := hv.1
      have := sub_pos.mpr hv.2
      unfold weight
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw hp), mul_comm (bound X Y Z)]
    exact mul_le_mul_of_nonneg_left (hp'.trans hb) hw
  · intro u hu v hv
    obtain ⟨ht, hb⟩ := rad_bounds X Y Z hu hv
    exact tendsto_const_nhds.mul (poly_limit (bp X Y Z) ht hb)

variable {X Y Z}

lemma pow_root (A : Axis) {u : ℝ} (hu : 0 ≤ u) : A.power (A.root u) = u := by
  unfold Axis.power Axis.root
  rw [mul_div_cancel_left₀ _ A.ha.ne', Real.rpow_inv_rpow hu A.hm.ne']

lemma root_pow (A : Axis) {x : ℝ} (hx : 0 ≤ x) : A.root (A.power x) = x := by
  unfold Axis.root Axis.power
  rw [Real.rpow_rpow_inv (div_nonneg hx A.ha.le) A.hm.ne', mul_div_cancel₀ _ A.ha.ne']

lemma root_strict (A : Axis) : StrictMonoOn A.root (Ici 0) := by
  intro u hu v _ h
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hu h (inv_pos.mpr A.hm)) A.ha

lemma pow_nn (A : Axis) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ A.power x :=
  Real.rpow_nonneg (div_nonneg hx A.ha.le) _

lemma le_root (A : Axis) {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    x ≤ A.root u ↔ A.power x ≤ u := by
  rw [← (root_strict A).le_iff_le (show A.power x ∈ Ici 0 from pow_nn A hx) (show u ∈ Ici 0 from hu),
    root_pow A hx]


lemma root_one (A : Axis) : A.root 1 = A.a := by simp [Axis.root]

lemma graph (X Y Z : Axis) (x y z : ℝ) :
    X.power |x| + Y.power |y| + Z.power |z| = 1 ↔
      |x| ≤ X.a ∧ |y| ≤ Y.root (1 - X.power |x|) ∧
      |z| = height X Y Z |x| |y| := by
  have hx : |x| ≤ X.a ↔ X.power |x| ≤ 1 := by
    simpa only [root_one] using le_root X (abs_nonneg x) zero_le_one
  rw [hx]
  unfold height
  constructor
  · intro e
    have hy := pow_nn Y (abs_nonneg y)
    have hz := pow_nn Z (abs_nonneg z)
    refine ⟨by linarith, (le_root Y (abs_nonneg y) (by linarith)).mpr (by linarith), ?_⟩
    rw [show 1 - X.power |x| - Y.power |y| = Z.power |z| by linarith,
      root_pow Z (abs_nonneg z)]
  · rintro ⟨hx',hy,hz⟩
    have hy' := (le_root Y (abs_nonneg y) (sub_nonneg.mpr hx')).mp hy
    rw [hz, pow_root Z (sub_nonneg.mpr hy')]
    ring

/- 用 u = (x/a)^m、v = (y/b)^n 换元。speed 是各轴逆函数的导数。 -/
def speed (A : Axis) (u : ℝ) := A.k * u^(A.m⁻¹-1)

lemma sp (A : Axis) {u : ℝ} (hu : 0 < u) : 0 < speed A u :=
  mul_pos (kp A) (Real.rpow_pos_of_pos hu _)

lemma dr (A : Axis) {u : ℝ} (hu : 0 < u) : HasDerivAt A.root (speed A u) u := by
  unfold Axis.root speed Axis.k
  rw [mul_assoc]
  exact (Real.hasDerivAt_rpow_const (p := A.m⁻¹) (Or.inl hu.ne')).const_mul A.a

lemma root_pos (A : Axis) {u : ℝ} (hu : 0 < u) : 0 < A.root u :=
  mul_pos A.ha (Real.rpow_pos_of_pos hu _)

lemma dpow (A : Axis) {u : ℝ} (hu : 0 < u) :
    HasDerivAt A.power (speed A u)⁻¹ (A.root u) := by
  have hp := root_pos A hu
  have hc : ContinuousAt A.power (A.root u) := by
    unfold Axis.power
    exact (continuousAt_id.div_const A.a).rpow_const
      (Or.inl (div_pos hp A.ha).ne')
  apply HasDerivAt.of_local_left_inverse hc _ (sp A hu).ne'
  · filter_upwards [lt_mem_nhds hp] with x hx
    exact root_pow A (le_of_lt hx)
  · rw [pow_root A hu.le]
    exact dr A hu

lemma subst_axis (A : Axis) {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) :
    (∫ x in Ioo 0 (A.root t), g x) =
      ∫ u in Ioo 0 t, speed A u * g (A.root u) := by
  have sub : Ioo 0 t ⊆ Ici (0:ℝ) := fun _ h => h.1.le
  have e : A.root '' Ioo 0 t = Ioo 0 (A.root t) := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨root_pos A hu.1, root_strict A hu.1.le ht.le hu.2⟩
    · intro hx
      refine ⟨A.power x, ⟨Real.rpow_pos_of_pos (div_pos hx.1 A.ha) _, ?_⟩, root_pow A hx.1.le⟩
      rw [← (root_strict A).lt_iff_lt (show A.power x ∈ Ici 0 from pow_nn A hx.1.le)
        (show t ∈ Ici 0 from ht.le), root_pow A hx.1.le]
      exact hx.2
  rw [← e, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (f' := speed A) (fun u hu => (dr A hu.1).hasDerivWithinAt)
    ((root_strict A).mono sub).injOn]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  rw [smul_eq_mul, abs_of_pos (sp A hu.1)]


def areaElement (f : Fn) : Fn := fun x y =>
  Real.sqrt (1 + (deriv (fun t => f t y) x)^2 + (deriv (f x) y)^2)

lemma tangent (X Y Z : Axis) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < 1-u-v) :
    areaElement (height X Y Z) (X.root u) (Y.root v) =
      Real.sqrt (1 + (-(speed X u)⁻¹ * speed Z (1-u-v))^2 +
        (-(speed Y v)⁻¹ * speed Z (1-u-v))^2) := by
  have dx := ((dpow X hu).const_sub 1).sub_const (Y.power (Y.root v))
  have dy := (dpow Y hv).const_sub (1 - X.power (X.root u))
  have dz : HasDerivAt Z.root (speed Z (1-u-v))
      (1-X.power (X.root u)-Y.power (Y.root v)) := by
    rw [pow_root X hu.le, pow_root Y hv.le]
    exact dr Z hw
  have ex : deriv (fun t => height X Y Z t (Y.root v)) (X.root u) =
      -(speed X u)⁻¹ * speed Z (1-u-v) := by
    rw [mul_comm]
    exact (dz.comp (X.root u) dx).deriv
  have ey : deriv (height X Y Z (X.root u)) (Y.root v) =
      -(speed Y v)⁻¹ * speed Z (1-u-v) := by
    rw [mul_comm]
    exact (dz.comp (Y.root v) dy).deriv
  unfold areaElement
  rw [ex, ey]

lemma adjust (A : Axis) {u : ℝ} (hu : 0 < u) :
    u^(A.d-1) * u^(A.m⁻¹-A.d) = u^(A.m⁻¹-1) ∧ u^(A.d-1) * u^(1-A.d) = 1 := by
  rw [← Real.rpow_add hu, ← Real.rpow_add hu, show A.d-1+(1-A.d) = 0 by ring,
    Real.rpow_zero, show A.d-1+(A.m⁻¹-A.d) = A.m⁻¹-1 by ring]
  exact ⟨rfl,rfl⟩

lemma product_rule (a b c d e i j k : ℝ) :
    a*b*c * (d*e*(i*j*k)) = (a*i) * (d*(b*j)) * (e*(c*k)) := by ring

/- 公共权重乘上三个有界单项式，分别还原面积元的三个分量。 -/
lemma factor (X Y Z : Axis) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < 1-u-v) :
    weight X.d Y.d Z.d u v * mon (first X Y Z) u v = speed Y v * speed Z (1-u-v) ∧
    weight X.d Y.d Z.d u v * mon (second X Y Z) u v = speed X u * speed Z (1-u-v) ∧
    weight X.d Y.d Z.d u v * mon (third X Y Z) u v = speed X u * speed Y v := by
  obtain ⟨hx, hx'⟩ := adjust X hu
  obtain ⟨hy, hy'⟩ := adjust Y hv
  obtain ⟨hz, hz'⟩ := adjust Z hw
  simp only [weight, mon, first, second, third, speed]
  refine ⟨?_, ?_, ?_⟩
  · rw [product_rule, hx', hy, hz, one_mul]
  · rw [product_rule, hx, hy', hz]
    ring
  · rw [product_rule, hx, hy, hz']
    ring


lemma area_algebra {x y z w a b c : ℝ} (hx : 0 < x) (hy : 0 < y) (hw : 0 < w)
    (ha : w*a = y*z) (hb : w*b = x*z) (hc : w*c = x*y) :
    x * (y * Real.sqrt (1 + (-x⁻¹*z)^2 + (-y⁻¹*z)^2)) =
      w * Real.sqrt (a^2 + b^2 + c^2) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow x, mul_pow y, mul_pow w, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    mul_add (w^2), mul_add (w^2), ← mul_pow w, ← mul_pow w, ← mul_pow w, ha, hb, hc]
  field_simp
  ring

lemma element (X Y Z : Axis) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < 1-u-v) :
    speed X u * (speed Y v * areaElement (height X Y Z) (X.root u) (Y.root v)) =
    density X Y Z u v := by
  rw [tangent X Y Z hu hv hw]
  obtain ⟨h1,h2,h3⟩ := factor X Y Z hu hv hw
  exact area_algebra (sp X hu) (sp Y hv) (by unfold weight; positivity) h1 h2 h3

lemma area (X Y Z : Axis) :
    graphArea X.a (fun x => Y.root (1-X.power x)) (height X Y Z) =
      ∫ u in Ioo (0:ℝ) 1, row (density X Y Z) u := by
  let f : ℝ → ℝ := fun x =>
    ∫ y in Ioo 0 (Y.root (1-X.power x)), areaElement (height X Y Z) x y
  change (∫ x in Ioo 0 X.a, f x) = _
  rw [← root_one X, subst_axis X zero_lt_one f]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  unfold f row
  rw [pow_root X hu.1.le, subst_axis Y (sub_pos.mpr hu.2), ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun v hv => element X Y Z hu.1 hv.1 (sub_pos.mpr hv.2)

/- 误差估计只用实数不等式，不需要关于极限与积分交换的额外假设。 -/
lemma poly_error {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (hb : Real.sqrt t ≤ d) (n : ℕ) :
    Real.sqrt t ≤ poly d t n + 2*d/((n:ℝ)+2) := by
  induction n with
  | zero => simpa [poly] using hb
  | succ n ih =>
    let e := Real.sqrt t - poly d t n
    let b := 2*d/((n:ℝ)+2)
    obtain ⟨hp, hs⟩ := poly_bounds hd ht hb n
    have he : 0 ≤ e := sub_nonneg.mpr hs
    have heb : e ≤ b := sub_le_iff_le_add'.mpr ih
    have hbd : b ≤ d := by
      unfold b
      rw [div_le_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
    have h1 : e - (t - poly d t n ^ 2)/(2*d) ≤ b - b^2/(2*d) := by
      have ha : e^2 ≤ t - poly d t n ^ 2 := by
        dsimp [e]
        nlinarith [Real.sq_sqrt ht, mul_nonneg hp (sub_nonneg.mpr hs)]
      have hm := mul_nonneg (sub_nonneg.mpr heb) (show 0 ≤ 2*d-b-e by linarith)
      field_simp
      nlinarith
    have h2 : b - b^2/(2*d) ≤ 2*d/((n:ℝ)+1+2) := by
      unfold b
      field_simp
      nlinarith
    rw [poly, Nat.cast_succ]
    unfold e at h1
    linarith

lemma Eval.le (hf : Eval f b) (hg : Eval g c)
    (h : ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) (1-u), f u v ≤ g u v) : b ≤ c := by
  rw [← hf.value, ← hg.value]
  apply integral_mono_ae hf.outer hg.outer
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact integral_mono_ae (hf.inner u hu) (hg.inner u hu)
    ((ae_restrict_mem measurableSet_Ioo).mono fun v hv => h u hu v hv)

variable (X Y Z : Axis)
def part (n : ℕ) : Fn := fun u v =>
  weight X.d Y.d Z.d u v * poly (bound X Y Z) (rad X Y Z u v) n

def value (n : ℕ) := iterate X Y Z n initial X.d Y.d Z.d

lemma part_eval (n : ℕ) : Eval (part X Y Z n) (value X Y Z n) := by
  unfold part value
  simpa only [mul_one] using
    rep_iter X Y Z n rep_one X.d Y.d Z.d (dp X) (dp Y) (dp Z)

lemma weight_nn {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) (1-u)) :
    0 ≤ weight X.d Y.d Z.d u v := by
  have := hu.1
  have := hv.1
  have := sub_pos.mpr hv.2
  unfold weight
  positivity

lemma value_mono : Monotone (value X Y Z) := by
  apply monotone_nat_of_le_succ
  intro n
  apply (part_eval X Y Z n).le (part_eval X Y Z (n+1))
  intro u hu v hv
  obtain ⟨ht,hb⟩ := rad_bounds X Y Z hu hv
  obtain ⟨hp, hs⟩ := poly_bounds (bp X Y Z) ht hb n
  apply mul_le_mul_of_nonneg_left _ (weight_nn X Y Z hu hv)
  rw [poly]
  exact le_add_of_nonneg_right (div_nonneg (by nlinarith [Real.sq_sqrt ht])
    (mul_pos zero_lt_two (bp X Y Z)).le)

lemma value_le (m n : ℕ) :
    value X Y Z m ≤ value X Y Z n +
      2 * bound X Y Z / ((n:ℝ)+2) * initial X.d Y.d Z.d := by
  apply (part_eval X Y Z m).le ((part_eval X Y Z n).add
    ((base (dp X) (dp Y) (dp Z)).mul _))
  intro u hu v hv
  obtain ⟨ht,hb⟩ := rad_bounds X Y Z hu hv
  have h := (poly_bounds (bp X Y Z) ht hb m).2.trans (poly_error (bp X Y Z) ht hb n)
  unfold part
  rw [mul_comm (2 * bound X Y Z / _), ← mul_add]
  exact mul_le_mul_of_nonneg_left h (weight_nn X Y Z hu hv)

lemma square_pos {q : Term} (hq : Good q) (hc : 0 < q.c) :
    0 < q.square initial X.d Y.d Z.d := by
  have hs := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (dp X) hq.2.1) hq.2.1
  have ht := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (dp Y) hq.2.2.1) hq.2.2.1
  have hr := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (dp Z) hq.2.2.2) hq.2.2.2
  exact mul_pos hc (mul_pos hc (mul_pos (beta_pos ht hr) (beta_pos hs (add_pos ht hr))))

lemma first_pos : 0 < value X Y Z 1 := by
  simp only [value, iterate, Pi.zero_apply, zero_add, sub_zero]
  exact div_pos (add_pos (add_pos
    (square_pos X Y Z (g1 X Y Z) (mul_pos (kp Y) (kp Z)))
    (square_pos X Y Z (g2 X Y Z) (mul_pos (kp X) (kp Z))))
    (square_pos X Y Z (g3 X Y Z) (mul_pos (kp X) (kp Y)))) (mul_pos zero_lt_two (bp X Y Z))

end
end SuperArea

open SuperArea in
theorem OMA.solution : type_of% @OMA.S_mo_349306_c2.main := by
  intro X Y Z
  refine ⟨graph X Y Z, ?_⟩
  rw [area]
  let L := ∫ u in Ioo (0:ℝ) 1, row (density X Y Z) u
  have h : Tendsto (value X Y Z) atTop (𝓝 L) := evaluation X Y Z
  have lo (n : ℕ) : value X Y Z n ≤ L :=
    ge_of_tendsto h ((eventually_ge_atTop n).mono fun _ hm => value_mono X Y Z hm)
  refine ⟨mul_pos (by norm_num) ((first_pos X Y Z).trans_le (lo 1)), tendsto_const_nhds.mul h, ?_⟩
  intro n
  refine ⟨mul_le_mul_of_nonneg_left (lo n) (by norm_num), ?_⟩
  have hi : L ≤ value X Y Z n + 2 * bound X Y Z / ((n:ℝ)+2) * initial X.d Y.d Z.d :=
    le_of_tendsto h (.of_forall fun m => value_le X Y Z m n)
  change 8 * L ≤ 8 * value X Y Z n + _
  refine (mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ 8 by norm_num)).trans_eq ?_
  ring

