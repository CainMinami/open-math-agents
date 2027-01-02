import OMAStatements.S_mo_487286_c2
open OMA.S_mo_487286_c2 Filter Asymptotics
open scoped Topology
noncomputable section
namespace CircleSolution

abbrev Plane := ℝ × ℝ
def chart (p : Plane) : Plane := ((1-p.2)*p.1, p.2 * Real.sqrt (1-p.1^2))

lemma inverse_exists : ∃ g : Plane → Plane, g 0 = 0 ∧ ContDiffAt ℝ 3 g 0 ∧
    ∀ᶠ p in 𝓝 (0 : Plane), chart (g p) = p := by
  have c : ContDiffAt ℝ 3 chart 0 := by
    unfold chart
    fun_prop (disch := norm_num)
  have e : chart 0 = 0 := by simp [chart]
  have f : HasFDerivAt chart (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) 0 := by
    have a := hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Plane))
    have b := hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Plane))
    have w : DifferentiableAt ℝ (fun p : Plane => Real.sqrt (1-p.1^2)) 0 := by
      fun_prop (disch := norm_num)
    convert ((b.const_sub (1 : ℝ)).mul a).prodMk (b.mul w.hasFDerivAt) using 1 <;> try rfl
    ext <;> simp
  have n : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  refine ⟨c.localInverse f n, ?_, ?_, ?_⟩
  · simpa only [e] using c.localInverse_apply_image f n
  · simpa only [e] using c.to_localInverse f n
  · simpa only [e, ContDiffAt.localInverse] using (c.hasStrictFDerivAt' f n).eventually_right_inverse

structure Branch where
  u : Plane → ℝ
  v : Plane → ℝ
  t : Plane → ℝ

namespace Branch

def D (b : Branch) (p : Plane) := b.u p ^ 2 - b.t p
def P (b : Branch) (h x : ℝ) :=
  ((h - b.v (h,x))^2 + 2*x*(b.u (h,x)-1))/4

structure Good (b : Branch) (p : Plane) : Prop where
  cu : ContDiffAt ℝ 3 b.u p
  cv : ContDiffAt ℝ 3 b.v p
  ct : ContDiffAt ℝ 3 b.t p
  pos : 1/2 < b.u p
  small : |b.t p| < 1/2
  reg : b.D p ≠ 0
  circ : b.u p ^ 2 + b.v p ^ 2 = 1
  first : p.1 = (1-b.t p)*b.v p
  second : p.2 = b.t p*b.u p

lemma exists_branch : ∃ b : Branch, ∀ᶠ p in 𝓝 (0 : Plane), b.Good p := by
  obtain ⟨g, g0, cg, ig⟩ := inverse_exists
  let b : Branch := ⟨fun p => Real.sqrt (1 - (g p).1^2), fun p => (g p).1, fun p => (g p).2⟩
  have cv : ContDiffAt ℝ 3 b.v 0 := cg.fst
  have ct : ContDiffAt ℝ 3 b.t 0 := cg.snd
  have cw : ContDiffAt ℝ 3 (fun p => 1 - b.v p ^ 2) 0 :=
    contDiffAt_const.sub (cv.pow 2)
  have pw : (0 : ℝ) < 1 - b.v 0 ^ 2 := by simp [b, g0]
  have cu : ContDiffAt ℝ 3 b.u 0 := cw.sqrt pw.ne'
  have cd : ContinuousAt b.D 0 := (cu.continuousAt.pow 2).sub ct.continuousAt
  refine ⟨b, ?_⟩
  filter_upwards [cu.eventually (by norm_num), cv.eventually (by norm_num),
    ct.eventually (by norm_num), cu.continuousAt.eventually (Ioi_mem_nhds
      (show (1 : ℝ)/2 < b.u 0 by norm_num [b, g0])),
    ct.continuousAt.abs.eventually (Iio_mem_nhds
      (show |b.t 0| < 1/2 by norm_num [b, g0])),
    cd.eventually_ne (show b.D 0 ≠ 0 by simp [D, b, g0]),
    cw.continuousAt.eventually (Ioi_mem_nhds pw), ig]
    with p hu hv ht hp hs hn hw hi
  refine ⟨hu,hv,ht,hp,hs,hn,?_,(congrArg Prod.fst hi).symm,(congrArg Prod.snd hi).symm⟩
  change Real.sqrt (1 - b.v p ^ 2) ^ 2 + b.v p ^ 2 = 1
  rw [Real.sq_sqrt (le_of_lt hw), sub_add_cancel]


/- 对圆方程与坐标变换求导，解出沿任意曲线的三个导数。 -/
lemma solve_rates (u v t du dv dt a c : ℝ) (unit : u^2 + v^2 = 1)
    (nd : u^2-t ≠ 0) (dc : 2*u*du + 2*v*dv = 0)
    (dh' : a = -dt*v + (1-t)*dv) (dx' : c = dt*u + t*du) :
    du = -v*(u*a+v*c)/(u^2-t) ∧ dv = u*(u*a+v*c)/(u^2-t) ∧
    dt = (v*t*a+u*(1-t)*c)/(u^2-t) := by
  refine ⟨(eq_div_iff nd).2 ?_, (eq_div_iff nd).2 ?_, (eq_div_iff nd).2 ?_⟩
  · linear_combination u*v*dh' + v^2*dx' + ((1-t)*u/2)*dc + t*du*unit
  · linear_combination -u^2*dh' - u*v*dx' - (v*t/2)*dc + t*dv*unit
  · linear_combination -v*t*dh' - u*(1-t)*dx' - ((1-t)*t/2)*dc + t*dt*unit

variable {b : Branch} {p : Plane}

def Near (b : Branch) (p : Plane) := ∀ᶠ q in 𝓝 p, b.Good q

lemma Near.here (g : b.Near p) : b.Good p := Filter.Eventually.self_of_nhds g
lemma Near.around (g : b.Near p) : ∀ᶠ q in 𝓝 p, b.Near q := eventually_eventually_nhds.mpr g

lemma rates {H X : ℝ → ℝ} {y a c : ℝ}
    (ha : HasDerivAt H a y) (hc : HasDerivAt X c y) (g : b.Near (H y,X y)) :
    let q := (H y,X y)
    HasDerivAt (fun z => b.u (H z,X z)) (-b.v q*(b.u q*a+b.v q*c)/b.D q) y ∧
    HasDerivAt (fun z => b.v (H z,X z)) (b.u q*(b.u q*a+b.v q*c)/b.D q) y ∧
    HasDerivAt (fun z => b.D (H z,X z))
      ((-2*b.u q*b.v q*(b.u q*a+b.v q*c) - (b.v q*b.t q*a+b.u q*(1-b.t q)*c))/b.D q) y := by
  let f := fun z => (H z, X z)
  have df : DifferentiableAt ℝ f y := (ha.prodMk hc).differentiableAt
  have du := ((g.here.cu.differentiableAt (by norm_num)).comp y df).hasDerivAt
  have dv := ((g.here.cv.differentiableAt (by norm_num)).comp y df).hasDerivAt
  have dt := ((g.here.ct.differentiableAt (by norm_num)).comp y df).hasDerivAt
  have ev : ∀ᶠ z in 𝓝 y, b.Good (f z) := df.continuousAt.eventually g
  have eu := (hasDerivAt_const y (1 : ℝ)).unique
    (((du.pow 2).add (dv.pow 2)).congr_of_eventuallyEq (ev.mono fun z hz => hz.circ.symm))
  have eh := ha.unique (((dt.const_sub 1).mul dv).congr_of_eventuallyEq
    (ev.mono fun z hz => hz.first))
  have ex := hc.unique ((dt.mul du).congr_of_eventuallyEq
    (ev.mono fun z hz => hz.second))
  let q := f y
  obtain ⟨hu,hv,ht⟩ := solve_rates (b.u q) (b.v q) (b.t q)
    (deriv (b.u ∘ f) y) (deriv (b.v ∘ f) y) (deriv (b.t ∘ f) y) a c
    g.here.circ g.here.reg (by simpa using eu.symm) eh ex
  refine ⟨hu ▸ du, hv ▸ dv, ?_⟩
  have dd := (du.pow 2).sub dt
  rw [hu, ht] at dd
  convert dd using 1 <;> try rfl
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, D, q, f]
  ring


variable {h x : ℝ}

lemma ratesH (g : b.Near (h,x)) :
    let q := (h,x)
    HasDerivAt (fun z => b.u (z,x)) (-b.v q*b.u q/b.D q) h ∧
    HasDerivAt (fun z => b.v (z,x)) (b.u q*b.u q/b.D q) h ∧
    HasDerivAt (fun z => b.D (z,x)) ((-2*b.u q*b.v q*b.u q - b.v q*b.t q)/b.D q) h := by
  simpa only [mul_one, mul_zero, add_zero] using
    rates (hasDerivAt_id' h) (hasDerivAt_const h x) g

lemma ratesX (g : b.Near (h,x)) :
    let q := (h,x)
    HasDerivAt (fun z => b.u (h,z)) (-b.v q*b.v q/b.D q) x ∧
    HasDerivAt (fun z => b.v (h,z)) (b.u q*b.v q/b.D q) x ∧
    HasDerivAt (fun z => b.D (h,z)) ((-2*b.u q*b.v q*b.v q - b.u q*(1-b.t q))/b.D q) x := by
  simpa only [mul_one, mul_zero, zero_add] using
    rates (hasDerivAt_const x h) (hasDerivAt_id' x) g

/- 势函数对参数的导数项在圆的切线方向相消。 -/
lemma gradH (g : b.Near (h,x)) : dh b.P h x = (h - b.v (h,x))/2 := by
  obtain ⟨du,dv,_⟩ := ratesH g
  have a := (((((hasDerivAt_id' h).sub dv).pow 2).add
    ((du.sub_const 1).const_mul (2*x))).div_const 4).deriv
  refine a.trans ?_
  have eh : h - b.v (h,x) = -b.t (h,x)*b.v (h,x) := by
    linear_combination g.here.first
  have ex : 2*x = 2*(b.t (h,x)*b.u (h,x)) := by
    linear_combination 2*g.here.second
  simp only [Pi.sub_apply, eh, ex, div_eq_mul_inv]
  ring

lemma gradX (g : b.Near (h,x)) : dx b.P h x = (b.u (h,x) - 1)/2 := by
  obtain ⟨du,dv,_⟩ := ratesX g
  have a := ((((dv.const_sub h).pow 2).add
    (((hasDerivAt_id' x).const_mul 2).mul (du.sub_const 1))).div_const 4).deriv
  refine a.trans ?_
  have eh : h - b.v (h,x) = -b.t (h,x)*b.v (h,x) := by
    linear_combination g.here.first
  have ex : 2*x = 2*(b.t (h,x)*b.u (h,x)) := by
    linear_combination 2*g.here.second
  simp only [eh, ex, div_eq_mul_inv]
  ring

lemma hh (g : b.Near (h,x)) :
    dh (dh b.P) h x = (1 - b.u (h,x)*b.u (h,x)/b.D (h,x))/2 := by
  have ev : ∀ᶠ z in 𝓝 h, b.Near (z,x) :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually g.around
  exact ((((hasDerivAt_id' h).sub (ratesH g).2.1).div_const 2).congr_of_eventuallyEq
    (ev.mono fun _ hz => gradH hz)).deriv

lemma xh (g : b.Near (h,x)) :
    dx (dh b.P) h x = -(b.u (h,x)*b.v (h,x)/b.D (h,x))/2 := by
  have ev : ∀ᶠ z in 𝓝 x, b.Near (h,z) :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually g.around
  exact ((((ratesX g).2.1.const_sub h).div_const 2).congr_of_eventuallyEq
    (ev.mono fun _ hz => gradH hz)).deriv

lemma xx (g : b.Near (h,x)) :
    dx (dx b.P) h x = -(b.v (h,x)*b.v (h,x)/b.D (h,x))/2 := by
  have ev : ∀ᶠ z in 𝓝 x, b.Near (h,z) :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually g.around
  have a := ((((ratesX g).1.sub_const 1).div_const 2).congr_of_eventuallyEq
    (ev.mono fun _ hz => gradX hz)).deriv
  exact a.trans (by ring)

lemma hhh (g : b.Near (h,x)) :
    let u := b.u (h,x)
    let v := b.v (h,x)
    let t := b.t (h,x)
    dh (dh (dh b.P)) h x = -3*u^2*v*t/(2*b.D (h,x)^3) := by
  have ev : ∀ᶠ z in 𝓝 h, b.Near (z,x) :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually g.around
  obtain ⟨du,dv,dd⟩ := ratesH g
  have a := (((((du.mul du).div dd g.here.reg).const_sub 1).div_const 2).congr_of_eventuallyEq
    (ev.mono fun _ hz => hh hz)).deriv
  refine a.trans ?_
  simp only [Pi.mul_apply]
  have hn := g.here.reg
  field_simp
  unfold D
  ring

lemma xhh (g : b.Near (h,x)) :
    let u := b.u (h,x)
    let v := b.v (h,x)
    let t := b.t (h,x)
    dx (dh (dh b.P)) h x = -(u^3*(1-t)+2*u*v^2*t)/(2*b.D (h,x)^3) := by
  have ev : ∀ᶠ z in 𝓝 x, b.Near (h,z) :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually g.around
  obtain ⟨du,dv,dd⟩ := ratesX g
  have a := (((((du.mul du).div dd g.here.reg).const_sub 1).div_const 2).congr_of_eventuallyEq
    (ev.mono fun _ hz => hh hz)).deriv
  refine a.trans ?_
  simp only [Pi.mul_apply]
  have hn := g.here.reg
  field_simp
  unfold D
  ring

lemma xxh (g : b.Near (h,x)) :
    let u := b.u (h,x)
    let v := b.v (h,x)
    let t := b.t (h,x)
    dx (dx (dh b.P)) h x = -(v^3*t+2*v*u^2*(1-t))/(2*b.D (h,x)^3) := by
  have ev : ∀ᶠ z in 𝓝 x, b.Near (h,z) :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually g.around
  obtain ⟨du,dv,dd⟩ := ratesX g
  have a := (((((du.mul dv).div dd g.here.reg).neg).div_const 2).congr_of_eventuallyEq
    (ev.mono fun _ hz => xh hz)).deriv
  refine a.trans ?_
  simp only [Pi.mul_apply]
  have hn := g.here.reg
  field_simp
  unfold D
  linear_combination -b.v (h,x)*b.u (h,x)^2*g.here.circ

lemma xxx (g : b.Near (h,x)) :
    let u := b.u (h,x)
    let v := b.v (h,x)
    let t := b.t (h,x)
    dx (dx (dx b.P)) h x = -3*v^2*u*(1-t)/(2*b.D (h,x)^3) := by
  have ev : ∀ᶠ z in 𝓝 x, b.Near (h,z) :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually g.around
  obtain ⟨du,dv,dd⟩ := ratesX g
  have a := (((((dv.mul dv).div dd g.here.reg).neg).div_const 2).congr_of_eventuallyEq
    (ev.mono fun _ hz => xx hz)).deriv
  refine a.trans ?_
  simp only [Pi.mul_apply]
  have hn := g.here.reg
  field_simp
  unfold D
  linear_combination -2*b.u (h,x)*b.v (h,x)^2*g.here.circ


/- 三阶张量的径向收缩化为同一标量。 -/
lemma contract (u v t h x d : ℝ) (e : u^2+v^2=1)
    (a : h=(1-t)*v) (c : x=t*u) :
    let H := -3*u^2*v*t/(2*d^3)
    let I := -(u^3*(1-t)+2*u*v^2*t)/(2*d^3)
    let J := -(v^3*t+2*v*u^2*(1-t))/(2*d^3)
    let K := -3*v^2*u*(1-t)/(2*d^3)
    let R := x^3*K + 3*x^2*h*J + 3*x*h^2*I + h^3*H
    x*K = R ∧ x*K = h*H ∧ h*H = R := by
  subst h x
  dsimp only
  have eq : t*u*(-3*v^2*u*(1-t)/(2*d^3)) = (1-t)*v*(-3*u^2*v*t/(2*d^3)) := by ring
  refine ⟨?_, eq, ?_⟩
  · simp only [div_eq_mul_inv]
    linear_combination 3*u^2*v^2*t*(1-t)*(2*d^3)⁻¹*e
  · simp only [div_eq_mul_inv]
    linear_combination 3*u^2*v^2*t*(1-t)*(2*d^3)⁻¹*e

lemma pde (g : b.Near (h,x)) :
    let A := x * dx (dx (dx b.P)) h x
    let B := h * dh (dh (dh b.P)) h x
    let C := x^3 * dx (dx (dx b.P)) h x + 3*x^2*h * dx (dx (dh b.P)) h x +
      3*x*h^2 * dx (dh (dh b.P)) h x + h^3 * dh (dh (dh b.P)) h x
    A = C ∧ A = B ∧ B = C := by
  dsimp only
  rw [hhh g, xhh g, xxh g, xxx g]
  exact contract _ _ _ _ _ _ g.here.circ g.here.first g.here.second


/- 用连续因子控制两个展开的余项。 -/
lemma bigO_of_factor {F G : ℝ → ℝ} {n : ℕ} (cg : ContinuousAt G 0)
    (ef : ∀ᶠ z in 𝓝 (0 : ℝ), F z = G z * z^n) :
    F =O[𝓝[≠] (0 : ℝ)] (fun z => z^n) := by
  apply IsBigO.of_bound (‖G 0‖ + 1)
  have e : ∀ᶠ z in 𝓝 (0 : ℝ), ‖G z‖ < ‖G 0‖ + 1 :=
    cg.norm.eventually (Iio_mem_nhds (by simp))
  filter_upwards [ef.filter_mono nhdsWithin_le_nhds, e.filter_mono nhdsWithin_le_nhds] with z h1 h2
  rw [h1, norm_mul]
  exact mul_le_mul_of_nonneg_right h2.le (norm_nonneg _)

def scaleH (p x y : ℝ) : ℝ :=
  256*p*(1-x)^10 + 64*y*x*(1-x)^9 + 16*y^2*x*(1-x)^6 +
  8*y^3*(1+x)*x*(1-x)^3 + y^4*x*(5+14*x+5*x^2)

set_option maxHeartbeats 1000000 in
lemma scaleH_eq (p h x : ℝ) (nx : 1-x ≠ 0) :
    256*(1-x)^10*(p-smallH h x) = scaleH p x (h^2) := by
  unfold smallH scaleH
  field_simp
  ring


/- 将 h²=(1-t)²(1-u²) 和 x=t u 代入并清除 (1-x) 的幂。
下式是提取 t(1-u)⁵ 后的多项式商。 -/
def polyH (u t : ℝ) : ℝ :=
  (-5*u^4 - 25*u^3 - 47*u^2 - 35*u) +
  t*(-14*u^5 - 30*u^4 + 30*u^3 + 102*u^2 + 40*u + 64) +
  t^2*(-5*u^6 + 87*u^5 + 365*u^4 + 553*u^3 + 420*u^2 - 220*u) +
  t^3*(40*u^6 - 176*u^5 - 1160*u^4 - 2040*u^3 - 640*u^2 - 504*u) +
  t^4*(-148*u^6 - 52*u^5 + 1214*u^4 + 1302*u^3 + 2350*u^2 + 486*u) +
  t^5*(328*u^6 + 996*u^5 + 1676*u^4 - 1676*u^3 - 996*u^2 - 328*u) +
  t^6*(-486*u^6 - 2350*u^5 - 1302*u^4 - 1214*u^3 + 52*u^2 + 148*u) +
  t^7*(504*u^6 + 640*u^5 + 2040*u^4 + 1160*u^3 + 176*u^2 - 40*u) +
  t^8*(220*u^6 - 420*u^5 - 553*u^4 - 365*u^3 - 87*u^2 + 5*u) +
  t^9*(-64*u^7 - 40*u^6 - 102*u^5 - 30*u^4 + 30*u^3 + 14*u^2) +
  t^10*(35*u^6 + 47*u^5 + 25*u^4 + 5*u^3)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma polyH_id (u t : ℝ) :
    scaleH ((t^2*(1-u^2)+2*(t*u)*(u-1))/4) (t*u) ((1-t)^2*(1-u^2))
    = t*(1-u)^5*polyH u t := by
  unfold scaleH polyH
  ring

set_option maxHeartbeats 1000000 in
lemma cont_polyH {U T : ℝ → ℝ} (cu : ContinuousAt U 0) (ct : ContinuousAt T 0) :
    ContinuousAt (fun z => polyH (U z) (T z)) 0 := by
  unfold polyH
  fun_prop

lemma Good.energy (g : b.Good (h,x)) :
    b.P h x = (b.t (h,x)^2*(1-b.u (h,x)^2)+2*x*(b.u (h,x)-1))/4 := by
  have a : h - b.v (h,x) = -b.t (h,x)*b.v (h,x) := by linear_combination g.first
  unfold P
  rw [a, mul_pow, neg_sq, show b.v (h,x)^2 = 1-b.u (h,x)^2 by linear_combination g.circ]

lemma Good.hsq (g : b.Good (h,x)) : h^2 = (1-b.t (h,x))^2*(1-b.u (h,x)^2) := by
  calc
    h^2 = ((1-b.t (h,x))*b.v (h,x))^2 := congrArg (· ^ 2) g.first
    _ = _ := by
      rw [mul_pow, show b.v (h,x)^2 = 1-b.u (h,x)^2 by linear_combination g.circ]

lemma Good.scaleH_id (g : b.Good (h,x)) (nx : 1-x ≠ 0) :
    256*(1-x)^10*(b.P h x - smallH h x) = b.t (h,x)*(1-b.u (h,x))^5*polyH (b.u (h,x)) (b.t (h,x)) := by
  rw [scaleH_eq _ _ _ nx, g.energy, g.hsq]
  generalize hu : b.u (h,x) = u
  generalize ht : b.t (h,x) = t
  have ex : x = t*u := by rw [← hu, ← ht]; exact g.second
  rw [ex]
  exact polyH_id _ _


lemma extract_factor (a f k z q w : ℝ) (m n : ℕ) (na : a ≠ 0) (nw : w ≠ 0)
    (ef : a*f = k^n*q) (ez : z^m = k*w) :
    f = q/(a*w^n) * z^(m*n) := by
  rw [pow_mul, ez, mul_pow, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero na (pow_ne_zero n nw))]
  linear_combination w^n*ef

lemma Good.up (g : b.Good p) : 0 < b.u p := lt_trans (by norm_num) g.pos
lemma Good.tp (g : b.Good p) : 0 < 1-b.t p := by
  have := (abs_lt.mp g.small).2
  linarith

lemma expansionH (g : b.Near (0,x)) (nx : 1-x ≠ 0) :
    (fun h => b.P h x - smallH h x) =O[𝓝[≠] (0 : ℝ)] (fun h => h^10) := by
  let U := fun h : ℝ => b.u (h,x)
  let T := fun h : ℝ => b.t (h,x)
  have cu : ContinuousAt U 0 :=
    g.here.cu.continuousAt.comp (f := fun z : ℝ => (z,x)) (continuousAt_id.prodMk continuousAt_const)
  have ct : ContinuousAt T 0 :=
    g.here.ct.continuousAt.comp (f := fun z : ℝ => (z,x)) (continuousAt_id.prodMk continuousAt_const)
  have hp := cont_polyH cu ct
  have nu : 0 < U 0 := g.here.up
  have nt : 0 < 1-T 0 := g.here.tp
  have na : 256*(1-x)^10 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nx)
  apply bigO_of_factor (G := fun z =>
    (T z * polyH (U z) (T z))/(256*(1-x)^10 * ((1-T z)^2*(1+U z))^5))
  · exact (ct.mul hp).div (continuousAt_const.mul
      ((((continuousAt_const.sub ct).pow 2).mul (continuousAt_const.add cu)).pow 5))
      (mul_ne_zero na (by positivity))
  · have e : ∀ᶠ z in 𝓝 (0 : ℝ), b.Good (z,x) :=
      (continuousAt_id.prodMk_nhds continuousAt_const).eventually g
    filter_upwards [e] with z gz
    have hu : 0 < U z := gz.up
    have ht : 0 < 1 - T z := gz.tp
    refine extract_factor _ _ (1-U z) z _ _ 2 5 na (by positivity) ?_ ?_
    · rw [gz.scaleH_id nx]
      unfold U T
      ring
    · rw [gz.hsq]
      unfold U T
      ring


/- 小 x 展开。记 s=√(1-h²)，则 (u-s)(u+s)=-(1-u²)(2t-t²)。
每用一次这个等式就能从余项中提取一个 t。 -/
lemma telescope (l d w t a₁ a₂ a₃ a₄ a₅ g₁ g₂ g₃ g₄ g₅ : ℝ)
    (r : d*l+w*(2*t-t^2) = 0)
    (e₁ : a₁ = d*g₁)
    (e₂ : a₂*l - 2*w*g₁ = d*g₂)
    (e₃ : a₃*l^2 - w*(2*g₂-l*g₁) = d*g₃)
    (e₄ : a₄*l^3 - w*(2*g₃-l*g₂) = d*g₄)
    (e₅ : a₅*l^4 - w*(2*g₄-l*g₃) = d*g₅) :
    l^5*(t*a₁+t^2*a₂+t^3*a₃+t^4*a₄+t^5*a₅) =
      t^6*(w*((t-2)*g₅+l*g₄)) := by
  linear_combination t*l^5*e₁ + t^2*l^4*e₂ + t^3*l^3*e₃ + t^4*l^2*e₄ + t^5*l*e₅ +
    (t*l^4*g₁+t^2*l^3*g₂+t^3*l^2*g₃+t^4*l*g₄+t^5*g₅)*r

def a₁ (u s : ℝ) := 8*s^11*u*(u-s)
def a₂ (u s : ℝ) := 4*s^11*(1-u^2)+4*s^9*(1-s^2)*u^2
def a₃ (u s : ℝ) := 4*s^6*(1-s^2)*u^3
def a₄ (u s : ℝ) := 4*s^3*(1-s^2)*(2-s^2)*u^4
def a₅ (u s : ℝ) := (1-s^2)*(4*(1-s^2)^2+13*(1-s^2)+4)*u^5

def g₁ (u s : ℝ) := 8*s^11*u
def g₂ (u s : ℝ) := 4*s^9*(2*s^2*u^2 - s^2 + 2*s*u + u^2)
def g₃ (u s : ℝ) :=
  4*s^6*(2*s^5*u^3 - 2*s^5*u + 2*s^4*u^2 - 2*s^4 - s^3*u^3 +
    2*s^3*u - s^2*u^4 + 4*s^2*u^2 + 3*s*u^3 + u^4)
def g₄ (u s : ℝ) :=
  4*s^3*(2*s^8*u^4 - 3*s^8*u^2 + s^8 + 4*s^7*u^3 - 4*s^7*u +
    2*s^6*u^4 + s^6*u^2 - 4*s^6 + 2*s^5*u^5 - 6*s^5*u^3 + s^4*u^6 -
    13*s^4*u^4 + 8*s^4*u^2 - 10*s^3*u^5 + 14*s^3*u^3 - 3*s^2*u^6 +
    14*s^2*u^4 + 8*s*u^5 + 2*u^6)
def g₅ (u s : ℝ) :=
  8*s^11*u^5 - 16*s^11*u^3 + 8*s^11*u + 16*s^10*u^4 - 32*s^10*u^2 + 16*s^10 -
  8*s^9*u^5 + 28*s^9*u^3 - 16*s^9*u - 16*s^8*u^6 + 68*s^8*u^4 - 32*s^8 -
  12*s^7*u^7 + 139*s^7*u^5 - 76*s^7*u^3 - 32*s^7*u - 4*s^6*u^8 +
  167*s^6*u^6 - 260*s^6*u^4 + 32*s^6*u^2 + 101*s^5*u^7 - 414*s^5*u^5 +
  144*s^5*u^3 + 25*s^4*u^8 - 382*s^4*u^6 + 256*s^4*u^4 - 194*s^3*u^7 +
  299*s^3*u^5 - 42*s^2*u^8 + 231*s^2*u^6 + 105*s*u^7 + 21*u^8

def polyX (u s t : ℝ) := (1-u^2)*((t-2)*g₅ u s+(u+s)*g₄ u s)
def seriesX (u s t : ℝ) :=
  t*a₁ u s+t^2*a₂ u s+t^3*a₃ u s+t^4*a₄ u s+t^5*a₅ u s

set_option maxHeartbeats 2000000 in
lemma polyX_id (u s t : ℝ) (r : (u-s)*(u+s)+(1-u^2)*(2*t-t^2) = 0) :
    (u+s)^5*seriesX u s t = t^6*polyX u s t := by
  refine telescope _ _ _ _ _ _ _ _ _ (g₁ u s) (g₂ u s) (g₃ u s) _ _ r ?_ ?_ ?_ ?_ ?_
  · unfold a₁ g₁
    ring
  · unfold a₂ g₁ g₂
    ring
  · unfold a₃ g₁ g₂ g₃
    ring
  · unfold a₄ g₂ g₃ g₄
    ring
  · unfold a₅ g₃ g₄ g₅
    ring

set_option maxHeartbeats 1000000 in
lemma cont_polyX {U T : ℝ → ℝ} (s : ℝ) (cu : ContinuousAt U 0) (ct : ContinuousAt T 0) :
    ContinuousAt (fun z => polyX (U z) s (T z)) 0 := by
  unfold polyX g₄ g₅
  fun_prop


set_option maxHeartbeats 1000000 in
lemma scaleX_eq (u s t h : ℝ) (hs : s = Real.sqrt (1-h^2)) (ns : 0 < s)
    (hy : h^2 = 1-s^2) :
    16*s^11*((t^2*(1-u^2)+2*(t*u)*(u-1))/4 - smallX h (t*u)) = seriesX u s t := by
  unfold smallX seriesX a₁ a₂ a₃ a₄ a₅
  dsimp only
  rw [← hs, show h^4 = (h^2)^2 by ring, hy]
  field_simp
  ring

lemma Good.scaleX_id (g : b.Good (h,x)) (s : ℝ) (hs : s = Real.sqrt (1-h^2))
    (ns : 0 < s) (hy : h^2 = 1-s^2) :
    ((b.u (h,x)+s)^5*(16*s^11))*(b.P h x - smallX h x) =
    b.t (h,x)^6*polyX (b.u (h,x)) s (b.t (h,x)) := by
  have r : (b.u (h,x)-s)*(b.u (h,x)+s)+(1-b.u (h,x)^2)*(2*b.t (h,x)-b.t (h,x)^2) = 0 := by
    linear_combination g.hsq - hy
  rw [mul_assoc, ← polyX_id _ _ _ r, g.energy]
  generalize hu : b.u (h,x) = u
  generalize ht : b.t (h,x) = t
  have ex : x = t*u := by rw [← hu, ← ht]; exact g.second
  rw [ex, scaleX_eq _ _ _ _ hs ns hy]


lemma expansionX (g : b.Near (h,0)) (ph : 0 < 1-h^2) :
    (fun x => b.P h x - smallX h x) =O[𝓝[≠] (0 : ℝ)] (fun x => x^6) := by
  let s := Real.sqrt (1-h^2)
  have ns : 0 < s := Real.sqrt_pos.2 ph
  have hy : h^2 = 1-s^2 := by
    unfold s
    rw [Real.sq_sqrt ph.le]
    ring
  let U := fun x : ℝ => b.u (h,x)
  let T := fun x : ℝ => b.t (h,x)
  have cu : ContinuousAt U 0 :=
    g.here.cu.continuousAt.comp (f := fun z : ℝ => (h,z)) (continuousAt_const.prodMk continuousAt_id)
  have ct : ContinuousAt T 0 :=
    g.here.ct.continuousAt.comp (f := fun z : ℝ => (h,z)) (continuousAt_const.prodMk continuousAt_id)
  apply bigO_of_factor (G := fun z =>
    polyX (U z) s (T z)/(((U z+s)^5*(16*s^11)) * (U z)^6))
  · have hu : 0 < U 0 := g.here.up
    exact (cont_polyX s cu ct).div
      ((((cu.add continuousAt_const).pow 5).mul continuousAt_const).mul (cu.pow 6)) (by positivity)
  · have e : ∀ᶠ z in 𝓝 (0 : ℝ), b.Good (h,z) :=
      (continuousAt_const.prodMk_nhds continuousAt_id).eventually g
    filter_upwards [e] with z gz
    have hu : 0 < U z := gz.up
    refine extract_factor _ _ (T z) z _ (U z) 1 6 (by positivity) hu.ne' ?_ ?_
    · exact gz.scaleX_id s rfl ns hy
    · rw [pow_one]
      exact gz.second

lemma smoothP (g : b.Good p) : ContDiffAt ℝ 3 (fun q : Plane => b.P q.1 q.2) p := by
  have cu := g.cu
  have cv := g.cv
  simp only [P, Prod.mk.eta]
  fun_prop

end Branch

end CircleSolution

open CircleSolution

theorem OMA.solution : type_of% @OMA.S_mo_487286_c2.main := by
  obtain ⟨b,hb⟩ := Branch.exists_branch
  have hn : ∀ᶠ p in 𝓝 (0 : Plane), b.Near p := eventually_eventually_nhds.mpr hb
  obtain ⟨ε,he,ball⟩ := Metric.eventually_nhds_iff.mp hn
  let r := min (ε/2) (1/2)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have re : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have zero : |(0 : ℝ)| < r := by simpa using hr
  have near : ∀ h x : ℝ, |h| < r → |x| < r → b.Near (h,x) := by
    intro h x hh hx
    apply ball
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (hh.trans re) (hx.trans re)
  refine ⟨b.P, r, hr, hr1, ?_, ?_, ?_⟩
  · intro h x hh hx
    have g := near h x hh hx
    have e := g.here
    exact ⟨⟨_,_,_,e.pos,e.small,e.circ,e.first,e.second,rfl⟩, Branch.smoothP e, Branch.pde g⟩
  · intro x hx
    exact Branch.expansionH (near _ _ zero hx)
      (sub_pos.mpr ((le_abs_self x).trans_lt (hx.trans hr1))).ne'
  · intro h hh
    apply Branch.expansionX (near _ _ hh zero)
    obtain ⟨l,u⟩ := abs_lt.mp (hh.trans hr1)
    nlinarith [mul_pos (sub_pos.mpr u) (show 0 < 1+h by linarith)]

