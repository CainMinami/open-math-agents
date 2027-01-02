import OMAStatements.S_mo_302016_c2
open OMA.S_mo_302016_c2 Filter Set MeasureTheory
open scoped Topology
noncomputable section

/-! Write ξ = x + i y and T = 1 - z². In ℂ × ℂ × ℝ the map on the sphere is

    (A exp(i a) ξ, T^(5/2) exp(i b) ξ² / 32, C).

The amplitude of the second mode is T^(7/2) / 32. The two poles both map
to (0,0,1). The longitude speed and the unit norm determine A and C.
The phase rates b' = W/T and a' = -2 m W/P cancel the mixed metric term.
The choice W² = G/R then gives unit meridian speed (lemma radial).

The second phase winds infinitely at each pole. Only its weighted sine
and cosine are used there. The factors T in M and K absorb the singular
derivatives, leaving a continuous factor L after two differentiations.
The metric calculation uses ambient tangent vectors even at the poles. -/
namespace Winds

def U := Ioo (-1.001 : ℝ) 1.001
def V := Ioo (-1 : ℝ) 1
def T (z : ℝ) := 1 - z^2
def Y (z : ℝ) := T z ^ 6 / 1024
def P (z : ℝ) := 1 - 4 * Y z
def R (z : ℝ) := z^2 + 3 * T z * Y z
def G (z : ℝ) := 3 + 36 * z^2 * T z - (576 * z^2 + 12) * Y z
def A (z : ℝ) := Real.sqrt (P z)
def C (z : ℝ) := Real.sqrt (R z)
def W (z : ℝ) := Real.sqrt (G z) / C z
def speed (z : ℝ) := -2 * (T z ^ 5 / 1024) * W z / P z
def prim (f : ℝ → ℝ) (z : ℝ) := ∫ u in (0 : ℝ)..z, f u
def a := prim speed
def b := prim (fun z => W z / T z)

variable {z : ℝ}

lemma good (hz : z ∈ U) : 0 < P z ∧ 0 < R z ∧ 0 < G z := by
  obtain ⟨hl,hr⟩ := hz
  have hz2 : z^2 ≤ 1.01 := by nlinarith
  have ht : -0.01 ≤ T z := by unfold T; linarith
  have hy : Y z ≤ 1 / 1024 := by
    have h : |T z| ≤ 1 := abs_le.mpr ⟨by linarith, by unfold T; nlinarith⟩
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h 6
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ T z ^ 6)] at h6
    unfold Y
    linarith
  have hy0 : 0 ≤ Y z := by unfold Y; positivity
  refine ⟨by unfold P; linarith, ?_, ?_⟩
  · unfold R
    by_cases h : z = 0
    · norm_num [h,T,Y]
    have ht' : T z = 1 - z^2 := rfl
    have hh := mul_le_mul_of_nonneg_left hy (sq_nonneg z)
    nlinarith [sq_pos_of_ne_zero h, congrArg (fun x => x * Y z) ht']
  · unfold G
    nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg z),
      mul_le_mul_of_nonneg_left ht (sq_nonneg z)]

lemma dT (z : ℝ) : HasDerivAt T (-2*z) z := by
  exact (((hasDerivAt_id' z).fun_pow 2).const_sub 1).congr_deriv (by norm_num)

lemma dA (hz : z ∈ U) : HasDerivAt A (24 * z * (T z^5 / 1024) / A z) z := by
  have hp : HasDerivAt P (48*z*(T z^5/1024)) z := by
    apply (((((dT z).fun_pow 6).div_const 1024).const_mul 4).const_sub 1).congr_deriv
    norm_num; ring
  apply (hp.sqrt (good hz).1.ne').congr_deriv
  unfold A
  ring

lemma dC (hz : z ∈ U) : HasDerivAt C (z * (1 - 21 * Y z) / C z) z := by
  have hr : HasDerivAt R (2*z*(1-21*Y z)) z := by
    apply (((hasDerivAt_id' z).fun_pow 2).add (((dT z).const_mul 3).fun_mul
      (((dT z).fun_pow 6).div_const 1024))).congr_deriv
    unfold Y
    norm_num; ring
  apply (hr.sqrt (good hz).2.1.ne').congr_deriv
  unfold C
  ring

lemma smA (hz : z ∈ U) : ContDiffAt ℝ 2 A z := by
  exact ContDiffAt.sqrt (f := P) (by unfold P Y T; fun_prop) (good hz).1.ne'
lemma smC (hz : z ∈ U) : ContDiffAt ℝ 2 C z := by
  exact ContDiffAt.sqrt (f := R) (by unfold R Y T; fun_prop) (good hz).2.1.ne'
lemma smW (hz : z ∈ U) : ContDiffAt ℝ 1 W z := by
  exact (ContDiffAt.sqrt (f := G) (by unfold G Y T; fun_prop)
    (good hz).2.2.ne').div ((smC hz).of_le (by norm_num))
      (Real.sqrt_pos.2 (good hz).2.1).ne'
lemma smSpeed (hz : z ∈ U) : ContDiffAt ℝ 1 speed z := by
  have hw := smW hz
  have hn := (good hz).1.ne'
  have hp : ContDiffAt ℝ 1 P z := by unfold P Y T; fun_prop
  have ht : ContDiffAt ℝ 1 T z := by unfold T; fun_prop
  unfold speed
  fun_prop (disch := assumption)

lemma dprim {l r : ℝ} {f : ℝ → ℝ} (h0 : (0:ℝ) ∈ Ioo l r)
    (hc : ∀ x ∈ Ioo l r, ContinuousAt f x) (hz : z ∈ Ioo l r) :
    HasDerivAt (prim f) (f z) z := by
  have hi : ContinuousOn f (uIcc 0 z) :=
    fun x hx => (hc x (ordConnected_Ioo.uIcc_subset h0 hz hx)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hc z hz) (hc z hz)

lemma da (hz : z ∈ U) : HasDerivAt a (speed z) z :=
  dprim (by norm_num [U] : (0:ℝ) ∈ U) (fun _ h => (smSpeed h).continuousAt) hz

lemma subUV (h : z ∈ V) : z ∈ U := by
  obtain ⟨hl,hr⟩ := h
  exact ⟨by linarith, by linarith⟩
lemma posT : 0 < T z ↔ z ∈ V := by
  simp only [T,V,mem_Ioo]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (z+1),sq_nonneg (z-1)]
  · rintro ⟨hl,hr⟩; nlinarith
lemma db (hz : z ∈ V) : HasDerivAt b (W z / T z) z :=
  dprim (f := fun x => W x / T x) (by norm_num [V] : (0:ℝ) ∈ V)
    (fun x h => (smW (subUV h)).continuousAt.div (dT x).continuousAt (posT.mpr h).ne') hz

lemma smoothTwo {f g : ℝ → ℝ} (hd : ∀ x ∈ U, HasDerivAt f (g x) x)
    (hc : ContDiffOn ℝ 1 g U) : ContDiffOn ℝ 2 f U := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen
    (show IsOpen U from isOpen_Ioo)]
  exact ⟨fun x h => (hd x h).differentiableAt.differentiableWithinAt,
    by simp, hc.congr fun x h => (hd x h).deriv⟩

lemma sma (hz : z ∈ U) : ContDiffAt ℝ 2 a z :=
  (smoothTwo (fun _ h => da h) (fun _ h => (smSpeed h).contDiffWithinAt)).contDiffAt
    (isOpen_Ioo.mem_nhds hz)

def L (f : ℝ → ℝ) (z : ℝ) := Real.sqrt (T z) * f (b z) / 32
def K (f : ℝ → ℝ) (z : ℝ) := T z * L f z
def M (f : ℝ → ℝ) (z : ℝ) := T z * K f z

structure Wave (f g : ℝ → ℝ) : Prop where
  bound : ∀ x, |f x| ≤ 1
  diff : ∀ x, HasDerivAt f (g x) x

variable {f g k : ℝ → ℝ}

lemma contL (hf : Wave f g) (z : ℝ) : ContinuousAt (L f) z := by
  by_cases h : 0 < T z
  · have hb := (db (posT.mp h)).continuousAt
    exact (((dT z).continuousAt.sqrt.mul
      ((hf.diff (b z)).continuousAt.comp hb)).div_const 32)
  have h0 : Real.sqrt (T z) = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)
  have ht : Tendsto (fun x => Real.sqrt (T x) / 32) (𝓝 z) (𝓝 0) := by
    simpa only [h0,zero_div] using ((dT z).continuousAt.sqrt.div_const 32).tendsto
  have he : L f z = 0 := by simp [L,h0]
  unfold ContinuousAt
  rw [he]
  have hb (x : ℝ) : |L f x| ≤ Real.sqrt (T x) / 32 := by
    rw [L,abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have := mul_le_mul_of_nonneg_left (hf.bound (b x)) (Real.sqrt_nonneg (T x))
    norm_num
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ht.neg :
    Tendsto (fun x => -(Real.sqrt (T x) / 32)) (𝓝 z) (𝓝 0)) ht
      (fun x => (abs_le.mp (hb x)).1) (fun x => (abs_le.mp (hb x)).2)

lemma vanish (hz : T z = 0) (hf : ContinuousAt f z) (h0 : f z = 0) :
    HasDerivAt (fun x => T x * f x) 0 z := by
  have ht := hasDerivAt_iff_tendsto_slope_zero.mp (dT z)
  have hx : Tendsto (fun t => z + t) (𝓝[≠] (0:ℝ)) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add
      (show Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds)
  have hu := ht.mul (hf.tendsto.comp hx)
  rw [h0,mul_zero] at hu
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply hu.congr'
  filter_upwards with t
  simp [hz,mul_assoc]

lemma dK (hf : Wave f g) (z : ℝ) :
    HasDerivAt (K f) (-3*z*L f z + W z * L g z) z := by
  rcases lt_trichotomy (T z) 0 with h|h|h
  · have he : K f =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(dT z).continuousAt.eventually (gt_mem_nhds h)] with x hx
      simp [K,L,Real.sqrt_eq_zero_of_nonpos (le_of_lt hx)]
    apply ((hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq he).congr_deriv
    simp [L, Real.sqrt_eq_zero_of_nonpos h.le]
  · apply (vanish h (contL hf z) (by simp [L,h])).congr_deriv
    simp [L,h]
  · have hf' := (hf.diff (b z)).comp z (db (posT.mp h))
    apply ((dT z).fun_mul ((((dT z).sqrt h.ne').fun_mul hf').div_const 32)).congr_deriv
    simp only [L, Function.comp_apply]
    have hs := Real.sqrt_pos.2 h
    field_simp
    ring_nf
    simp only [Real.sq_sqrt h.le]
    ring

lemma dM (hf : Wave f g) (z : ℝ) :
    HasDerivAt (M f) (-5*z*K f z + W z * K g z) z := by
  apply ((dT z).fun_mul (dK hf z)).congr_deriv
  unfold K; ring

lemma smK (hf : Wave f g) (hg : Wave g k) : ContDiffOn ℝ 1 (K f) U := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen
    (show IsOpen U from isOpen_Ioo)]
  refine ⟨fun x _ => (dK hf x).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hc : ContinuousOn (fun z => -3*z*L f z + W z * L g z) U := by
    intro x hx
    exact ((((continuousAt_const.mul continuousAt_id).mul (contL hf x))).add
      ((smW hx).continuousAt.mul (contL hg x))).continuousWithinAt
  exact (contDiffOn_zero.mpr hc).congr fun x _ => (dK hf x).deriv

lemma smM {j : ℝ → ℝ} (hf : Wave f g) (hg : Wave g k) (hk : Wave k j) (hz : z ∈ U) :
    ContDiffAt ℝ 2 (M f) z := by
  have hc : ContDiffOn ℝ 1 (fun z => -5*z*K f z + W z * K g z) U :=
    (((contDiffOn_const.mul contDiffOn_id).mul (smK hf hg))).add
      (ContDiffOn.mul (f := W) (fun _ h => (smW h).contDiffWithinAt) (smK hg hk))
  exact (smoothTwo (fun x _ => dM hf x) hc).contDiffAt (isOpen_Ioo.mem_nhds hz)

lemma wc : Wave Real.cos (fun x => -Real.sin x) :=
  ⟨Real.abs_cos_le_one, Real.hasDerivAt_cos⟩
lemma ws : Wave Real.sin Real.cos :=
  ⟨Real.abs_sin_le_one, Real.hasDerivAt_sin⟩
lemma wn : Wave (fun x => -Real.sin x) (fun x => -Real.cos x) :=
  ⟨fun x => by simpa using Real.abs_sin_le_one x, fun x => (Real.hasDerivAt_sin x).neg⟩
lemma wm : Wave (fun x => -Real.cos x) Real.sin :=
  ⟨fun x => by simpa using Real.abs_cos_le_one x,
    fun x => (Real.hasDerivAt_cos x).neg.congr_deriv (neg_neg _)⟩

def u (z : ℝ) := A z * Real.cos (a z)
def v (z : ℝ) := A z * Real.sin (a z)
def r := M Real.cos
def s := M Real.sin
def m (z : ℝ) := T z ^ 5 / 1024
def u₁ (z : ℝ) := 24*z*m z / A z * Real.cos (a z) - A z * Real.sin (a z) * speed z
def v₁ (z : ℝ) := 24*z*m z / A z * Real.sin (a z) + A z * Real.cos (a z) * speed z
def r₁ (z : ℝ) := -5*z*K Real.cos z - W z * K Real.sin z
def s₁ (z : ℝ) := -5*z*K Real.sin z + W z * K Real.cos z
def C₁ (z : ℝ) := z * (1 - 21 * Y z) / C z

lemma du (hz : z ∈ U) : HasDerivAt u (u₁ z) z := by
  apply ((dA hz).fun_mul (da hz).cos).congr_deriv
  unfold u₁ m; ring
lemma dv (hz : z ∈ U) : HasDerivAt v (v₁ z) z := by
  apply ((dA hz).fun_mul (da hz).sin).congr_deriv
  unfold v₁ m; ring
lemma dr (z : ℝ) : HasDerivAt r (r₁ z) z := by
  apply (dM wc z).congr_deriv
  unfold r₁ K L; ring
lemma ds (z : ℝ) : HasDerivAt s (s₁ z) z := dM ws z

lemma Yeq (z : ℝ) : Y z = T z * m z := by unfold Y m; ring

lemma first (hz : z ∈ U) :
    u z ^ 2 + v z ^ 2 = P z ∧
    u z * u₁ z + v z * v₁ z = 24 * z * m z ∧
    u z * v₁ z - v z * u₁ z = -2 * m z * W z ∧
    u₁ z ^ 2 + v₁ z ^ 2 = (576*z^2+4*W z^2)*m z^2 / P z := by
  have ha : A z ^ 2 = P z := Real.sq_sqrt (good hz).1.le
  have hp := (good hz).1.ne'
  have hn : A z ≠ 0 := (Real.sqrt_pos.2 (good hz).1).ne'
  have h : Real.sin (a z)^2 + Real.cos (a z)^2 = 1 := Real.sin_sq_add_cos_sq _
  have he : speed z = -2 * m z * W z / P z := rfl
  unfold u v u₁ v₁
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination A z ^ 2 * h + ha
  · field_simp
    ring_nf
    rw [show Real.sin (a z)^2 = 1 - Real.cos (a z)^2 by linarith]
    ring
  · calc
      _ = A z ^ 2 * speed z := by linear_combination A z ^ 2 * speed z * h
      _ = _ := by rw [ha, he]; field_simp
  · calc
      _ = (24*z*m z / A z)^2 + A z ^ 2 * speed z ^ 2 := by
        linear_combination ((24*z*m z / A z)^2 + A z ^ 2 * speed z ^ 2) * h
      _ = _ := by rw [div_pow,ha,he]; field_simp; ring

lemma second (ht : 0 ≤ T z) :
    r z ^ 2 + s z ^ 2 = m z ∧
    T z * (r z * r₁ z + s z * s₁ z) = -5 * z * m z ∧
    T z * (r z * s₁ z - s z * r₁ z) = m z * W z ∧
    T z ^ 2 * (r₁ z ^ 2 + s₁ z ^ 2) = (25*z^2+W z^2)*m z := by
  have h : r z ^ 2 + s z ^ 2 = m z := by
    unfold r s M K L m
    rw [show T z ^ 5 / 1024 = T z ^ 4 * Real.sqrt (T z)^2 / 1024 by
          rw [Real.sq_sqrt ht]; ring]
    linear_combination (T z ^ 4 * Real.sqrt (T z)^2 / 1024) *
      Real.sin_sq_add_cos_sq (b z)
  have hr : T z * r₁ z = -5*z*r z - W z * s z := by unfold r₁ r s M; ring
  have hs : T z * s₁ z = -5*z*s z + W z * r z := by unfold s₁ r s M; ring
  refine ⟨h,?_,?_,?_⟩
  · linear_combination r z * hr + s z * hs - 5*z*h
  · linear_combination r z * hs - s z * hr + W z * h
  · rw [mul_add,← mul_pow,← mul_pow,hr,hs]
    linear_combination (25*z^2+W z^2)*h

lemma radial (hz : z ∈ U) :
    T z * ((576*z^2+4*W z^2)*m z^2 / P z) + (25*z^2+W z^2)*m z
      - 2*z*(24*z*m z + 2*(-5*z*m z)) + C₁ z^2 = 1 := by
  have hp := (good hz).1.ne'
  have hr := (good hz).2.1.ne'
  have hc : C z^2 = R z := Real.sq_sqrt (good hz).2.1.le
  have hw : W z^2 = G z / R z := by
    rw [W, div_pow, hc, Real.sq_sqrt (good hz).2.2.le]
  unfold C₁
  rw [div_pow, hc, hw]
  field_simp
  unfold P R G
  rw [Yeq]
  generalize m z = q
  unfold T
  ring

def X (p : E) := p.1
def H (p : E) := p.2.1
def Z (p : E) := p.2.2
def B (p : E) := X p ^ 2 - H p ^ 2
def J (p : E) := 2 * X p * H p

def re (f g : ℝ → ℝ) (x y : E → ℝ) (p : E) := f (Z p) * x p - g (Z p) * y p
def im (f g : ℝ → ℝ) (x y : E → ℝ) (p : E) := f (Z p) * y p + g (Z p) * x p

def line (p q : E) (t : ℝ) : E :=
  (p.1 + t * q.1, p.2.1 + t * q.2.1, p.2.2 + t * q.2.2)
lemma atZero (p q : E) : line p q 0 = p := by simp [line]
lemma shift (x d : ℝ) : HasDerivAt (fun t => x + t*d) d 0 :=
  (((hasDerivAt_id' (0:ℝ)).mul_const d).const_add x).congr_deriv (by simp)

lemma along {p q : E} {d : ℝ} (hf : HasDerivAt f d (Z p)) :
    HasDerivAt (fun t => f (Z (line p q t))) (d * Z q) 0 := by
  have he : HasDerivAt f d (Z (line p q 0)) := by rw [atZero]; exact hf
  have hl : HasDerivAt (fun t => Z (line p q t)) (Z q) 0 := shift (Z p) (Z q)
  exact he.comp 0 hl

lemma pairSize (f g : ℝ → ℝ) (x y : E → ℝ) (p : E) :
    re f g x y p ^ 2 + im f g x y p ^ 2 =
      (f (Z p)^2 + g (Z p)^2) * (x p ^ 2 + y p ^ 2) := by
  unfold re im; ring

lemma pairD {p q : E} {x y : E → ℝ} {df dg dx dy : ℝ}
    (hf : HasDerivAt f df (Z p)) (hg : HasDerivAt g dg (Z p))
    (hx : HasDerivAt (fun t => x (line p q t)) dx 0)
    (hy : HasDerivAt (fun t => y (line p q t)) dy 0) :
    D (re f g x y) p q ^ 2 + D (im f g x y) p q ^ 2 =
    (f (Z p)^2 + g (Z p)^2) * (dx^2 + dy^2) +
    (x p^2 + y p^2) * (df^2+dg^2) * Z q^2 +
    2 * (f (Z p)*df + g (Z p)*dg) * (x p*dx+y p*dy) * Z q +
    2 * (f (Z p)*dg - g (Z p)*df) * (x p*dy-y p*dx) * Z q := by
  have ha := along (q := q) hf
  have hb := along (q := q) hg
  have h₁ := ((ha.fun_mul hx).fun_sub (hb.fun_mul hy)).deriv
  have h₂ := ((ha.fun_mul hy).fun_add (hb.fun_mul hx)).deriv
  change deriv (fun t => re f g x y (line p q t)) 0 ^ 2 +
    deriv (fun t => im f g x y (line p q t)) 0 ^ 2 = _
  unfold re im
  simp only [atZero] at h₁ h₂
  rw [h₁,h₂]
  ring

lemma quad (p : E) : B p^2 + J p^2 = (X p^2 + H p^2)^2 := by
  unfold B J; ring

lemma modeTwo (p q : E) :
    D (re r s B J) p q ^ 2 + D (im r s B J) p q ^ 2 =
    (r (Z p)^2 + s (Z p)^2) * (4 * (X p^2+H p^2) * (X q^2+H q^2)) +
    (X p^2+H p^2)^2 * (r₁ (Z p)^2+s₁ (Z p)^2) * Z q^2 +
    4 * ((X p^2+H p^2) * (r (Z p)*r₁ (Z p) + s (Z p)*s₁ (Z p))) *
      (X p*X q+H p*H q) * Z q +
    4 * ((X p^2+H p^2) * (r (Z p)*s₁ (Z p) - s (Z p)*r₁ (Z p))) *
      (X p*H q-H p*X q) * Z q := by
  have hx : HasDerivAt (fun t => X (line p q t)) (X q) 0 := shift _ _
  have hy : HasDerivAt (fun t => H (line p q t)) (H q) 0 := shift _ _
  have hB : HasDerivAt (fun t => B (line p q t)) (2*X p*X q-2*H p*H q) 0 := by
    apply ((hx.fun_pow 2).sub (hy.fun_pow 2)).congr_deriv
    norm_num [atZero]
  have hJ : HasDerivAt (fun t => J (line p q t)) (2*X q*H p+2*X p*H q) 0 := by
    apply ((hx.const_mul 2).fun_mul hy).congr_deriv
    rw [atZero]
  rw [pairD (dr _) (ds _) hB hJ, quad]
  unfold B J
  ring

lemma onSphere {p : E} (hp : unit p) :
    X p^2 + H p^2 = T (Z p) ∧ 0 ≤ T (Z p) ∧ Z p ∈ U := by
  change X p^2 + H p^2 + Z p^2 = 1 at hp
  have ht : X p^2 + H p^2 = T (Z p) := by unfold T; linarith
  have hn : 0 ≤ T (Z p) := by rw [← ht]; positivity
  refine ⟨ht,hn,?_⟩
  unfold T at hn
  constructor <;> nlinarith [sq_nonneg (Z p+1),sq_nonneg (Z p-1)]

lemma size {p : E} (hp : unit p) :
    re u v X H p ^ 2 + im u v X H p ^ 2 + re r s B J p ^ 2 +
      im r s B J p ^ 2 + C (Z p) ^ 2 = 1 := by
  obtain ⟨ht,hn,hz⟩ := onSphere hp
  have hc : C (Z p)^2 = R (Z p) := Real.sq_sqrt (good hz).2.1.le
  rw [add_assoc (_ + _) (re r s B J p ^ 2), pairSize, pairSize, quad, ht, hc,
    (first hz).1, (second hn).1]
  unfold P R
  rw [Yeq]
  unfold T
  ring

lemma metric {p q : E} (hp : unit p)
    (hq : X p * X q + H p * H q + Z p * Z q = 0) :
    D (re u v X H) p q ^ 2 + D (im u v X H) p q ^ 2 +
      D (re r s B J) p q ^ 2 + D (im r s B J) p q ^ 2 +
      D (fun x => C (Z x)) p q ^ 2 = X q ^ 2 + H q ^ 2 + Z q ^ 2 := by
  obtain ⟨ht,hn,hz⟩ := onSphere hp
  have hx : HasDerivAt (fun t => X (line p q t)) (X q) 0 := shift _ _
  have hy : HasDerivAt (fun t => H (line p q t)) (H q) 0 := shift _ _
  have hc : D (fun x => C (Z x)) p q = C₁ (Z p) * Z q :=
    (along (q := q) (dC hz)).deriv
  have hd : X p*X q + H p*H q = -(Z p*Z q) := by linarith
  obtain ⟨ha,hb,he,hf⟩ := first hz
  obtain ⟨hi,hj,hk,hl⟩ := second hn
  rw [add_assoc (_ + _) (D (re r s B J) p q ^ 2), pairD (du hz) (dv hz) hx hy,
      modeTwo, hc, ht, hd, ha,hb,he,hf,hi,hj,hk,hl]
  have hw : P (Z p) + 4 * T (Z p) * m (Z p) = 1 := by
    rw [P,Yeq]; ring
  linear_combination (X q^2+H q^2) * hw + Z q^2 * radial hz

lemma smZ (p : E) : ContDiffAt ℝ 2 Z p := by unfold Z; fun_prop

lemma smoothPair {p : E} {x y : E → ℝ}
    (hf : ContDiffAt ℝ 2 f (Z p)) (hg : ContDiffAt ℝ 2 g (Z p))
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) :
    ContDiffAt ℝ 2 (re f g x y) p ∧ ContDiffAt ℝ 2 (im f g x y) p := by
  have he := hf.comp p (smZ p)
  have hh := hg.comp p (smZ p)
  exact ⟨(he.mul hx).sub (hh.mul hy), (he.mul hy).add (hh.mul hx)⟩

end Winds
open Winds

theorem OMA.solution : type_of% @OMA.S_mo_302016_c2.main := by
  refine ⟨re u v X H, im u v X H, re r s B J, im r s B J, fun p => C (Z p), ?_, ?_⟩
  · intro p hp
    have hz := (onSphere hp).2.2
    have hu : ContDiffAt ℝ 2 u (Z p) := (smA hz).mul (sma hz).cos
    have hv : ContDiffAt ℝ 2 v (Z p) := (smA hz).mul (sma hz).sin
    have hx : ContDiffAt ℝ 2 X p := by unfold X; fun_prop
    have hy : ContDiffAt ℝ 2 H p := by unfold H; fun_prop
    have hb : ContDiffAt ℝ 2 B p := by unfold B X H; fun_prop
    have hj : ContDiffAt ℝ 2 J p := by unfold J X H; fun_prop
    obtain ⟨hf,hg⟩ := smoothPair hu hv hx hy
    obtain ⟨hh,hi⟩ := smoothPair (smM wc wn wm hz) (smM ws wc wn hz) hb hj
    exact ⟨hf,hg,hh,hi,(smC hz).comp p (smZ p),size hp,fun _ h => metric hp h⟩
  · refine ⟨(0,0,1),(0,0,-1),?_⟩
    norm_num [OMA.S_mo_302016_c2.unit,re,im,B,J,X,H,Z,C,R,Y,T]

end
