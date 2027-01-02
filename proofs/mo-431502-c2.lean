import OMAStatements.S_mo_431502_c2

open Set Complex OMA.S_mo_431502_c2
open scoped Manifold ContDiff Real
noncomputable section
namespace Counterexample

/- 采用 MathOverflow 原帖中 Adrien 提出的 y = x。
以下直接计算 Goldman 括号，并证明每个同类代表都与固定的八字曲线相交。 -/

/- 连续对数在参数转过一整圈后的增量。 -/
def Turn (f : Circle → ℂ) (d : ℂ) : Prop :=
  ∃ l : ℝ → ℂ, Continuous l ∧ (∀ t, exp (l t) = f (Circle.exp t)) ∧
    ∀ t, l (t + 2 * π) = l t + d

lemma log_unique {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {u v : X → ℂ} (hu : Continuous u) (hv : Continuous v)
    (he : ∀ x, exp (u x) = exp (v x)) (a : X) (ha : u a = v a) : u = v :=
  Complex.isCoveringMap_exp.eq_of_comp_eq hu hv (funext fun x => Subtype.ext (he x)) a ha

lemma Turn.unique {f : Circle → ℂ} {d e : ℂ} (h : Turn f d) (k : Turn f e) : d = e := by
  obtain ⟨l, hl, el, pl⟩ := h
  obtain ⟨m, hm, em, pm⟩ := k
  have E : l = fun t => m t + (l 0 - m 0) := by
    refine log_unique hl (by fun_prop) (fun t => ?_) 0 (by ring)
    simp only [exp_add, exp_sub, el, em]
    rw [div_self (by rw [← em]; exact exp_ne_zero _), mul_one]
  have := congrFun E (0 + 2 * π)
  rw [pl, pm] at this
  linear_combination this

lemma Turn.deform {f g : Circle → ℂ} {d : ℂ} (h : Turn f d)
    (F : unitInterval × Circle → ℂ) (hc : Continuous F) (hn : ∀ p, F p ≠ 0)
    (h0 : ∀ z, F (0,z) = f z) (h1 : ∀ z, F (1,z) = g z) : Turn g d := by
  obtain ⟨l, hl, el, pl⟩ := h
  let B : C(unitInterval × ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨F (p.1, Circle.exp p.2), hn _⟩, by fun_prop⟩
  have hB (t : ℝ) : B (0,t) = (⟨exp (l t), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    Subtype.ext ((h0 _).trans (el t).symm)
  let L := Complex.isCoveringMap_exp.liftHomotopy B ⟨l, hl⟩ hB
  have eL (s : unitInterval) (t : ℝ) : exp (L (s,t)) = F (s,Circle.exp t) :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts B ⟨l, hl⟩ hB) (s,t))
  have zL (t : ℝ) : L (0,t) = l t :=
    Complex.isCoveringMap_exp.liftHomotopy_zero B ⟨l, hl⟩ hB t
  refine ⟨fun t => L (1,t), by fun_prop, fun t => (eL _ _).trans (h1 _), fun t => ?_⟩
  have r : (fun s => L (s,t + 2 * π)) = fun s => L (s,t) + d := by
    refine log_unique (by fun_prop) (by fun_prop) (fun s => ?_) 0 (by simp only [zL, pl])
    have hd : exp d = 1 := by
      apply mul_left_cancel₀ (exp_ne_zero (l t))
      rw [← exp_add, ← pl, el, el, Circle.periodic_exp, mul_one]
    rw [eL, exp_add, eL, Circle.periodic_exp, hd, mul_one]
  exact congrFun r 1

def tau : ℂ := 2 * π * I

lemma tau_ne : tau ≠ 0 := by unfold tau; simp [Real.pi_ne_zero]

lemma turn_const (c : ℂ) (h : c ≠ 0) : Turn (fun _ => c) 0 :=
  ⟨fun _ => log c, continuous_const, fun _ => exp_log h, fun _ => (add_zero _).symm⟩

lemma turn_circle : Turn (fun z => 2 * (z : ℂ)) tau := by
  refine ⟨fun t => log 2 + t * I, by fun_prop, fun t => ?_, fun t => ?_⟩
  · rw [exp_add, exp_log (by norm_num : (2 : ℂ) ≠ 0)]
    rfl
  · simp only [ofReal_add, ofReal_mul, ofReal_ofNat, tau]
    ring

lemma Turn.smaller {f g : Circle → ℂ} {d : ℂ} (h : Turn f d)
    (hf : Continuous f) (hg : Continuous g) (hs : ∀ z, ‖g z‖ < ‖f z‖) :
    Turn (fun z => f z + g z) d := by
  refine h.deform (fun p => f p.2 + (p.1.val : ℂ) * g p.2) (by fun_prop)
    (fun p he => ?_) (by simp) (by simp)
  have k := congrArg norm (eq_neg_of_add_eq_zero_left he)
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.1.property.1] at k
  exact (hs p.2).not_ge (k.le.trans (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2))

lemma Turn.no_half {f : Circle → ℂ} (h : Turn f tau)
    (hp : ∀ z, f (z * Circle.exp π) = f z) : False := by
  obtain ⟨l, hl, el, pl⟩ := h
  let c := l π - l 0
  have ec : exp c = 1 := by
    rw [show c = l π - l 0 from rfl, exp_sub, el, el, Circle.exp_zero,
      show f (Circle.exp π) = f 1 by simpa using hp 1]
    exact div_self (by rw [← Circle.exp_zero, ← el]; exact exp_ne_zero _)
  have shift : (fun t => l (t + π)) = fun t => l t + c := by
    refine log_unique (by fun_prop) (by fun_prop) (fun t => ?_) 0 (by simp [c])
    rw [el, Circle.exp_add, hp, exp_add, el, ec, mul_one]
  have eq : c = π * I := by
    have e := pl 0
    rw [zero_add, two_mul, congrFun shift π] at e
    unfold tau at e
    unfold c at *
    linear_combination e / 2
  rw [eq, exp_pi_mul_I] at ec
  norm_num at ec

/- 若不存在相反的两个值，可将 2f(z) 变形为 f(z)+f(-z)。
后者的周期只有半圈，绕数必为偶数，与原来的一圈矛盾。 -/
lemma Turn.opposite {f : Circle → ℂ} (h : Turn f tau) (hf : Continuous f) :
    ∃ s t, f s + f t = 0 := by
  by_contra! hn
  have dbl : Turn (fun z => f z + f z) tau := by
    obtain ⟨l, hl, el, pl⟩ := h
    refine ⟨fun t => log 2 + l t, by fun_prop, fun t => ?_, fun t => ?_⟩
    · rw [exp_add, exp_log (by norm_num : (2 : ℂ) ≠ 0), el, two_mul]
    · simp only [pl, add_assoc]
  have k : Turn (fun z => f z + f (z * Circle.exp π)) tau :=
    dbl.deform (fun p => f p.2 + f (p.2 * Circle.exp (p.1.val * π))) (by fun_prop)
      (fun _ => hn _ _) (by simp) (by simp)
  apply k.no_half
  intro z
  rw [mul_assoc, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi, mul_one, add_comm]

/- 曲面是去掉 0 和 4 的复平面。取以 1 为圆心的圆，再将其逐点平方。 -/
def U : TopologicalSpace.Opens ℂ :=
  ⟨({0,4} : Set ℂ)ᶜ, ((Set.finite_singleton _).insert _).isClosed.isOpen_compl⟩

instance : ConnectedSpace U :=
  isConnected_iff_connectedSpace.mp
    (Set.Countable.isConnected_compl_of_one_lt_rank (E := ℂ)
      (by rw [Complex.rank_real_complex]; norm_num) (s := {0,4}) (by simp))

/- 半径严格介于 1 和 3 之间，保证平方后避开两个穿孔。 -/
def Good (c : ℂ) := 1 < normSq c ∧ normSq c < 9

def pt (c : ℂ) (z : Circle) := 1 + c * (z : ℂ)

lemma rad (c : ℂ) (z : Circle) : normSq (pt c z - 1) = normSq c := by
  simp [pt, Circle.normSq_coe]

lemma valid {c : ℂ} (h : Good c) (z : Circle) : pt c z ^ 2 ∈ U := by
  have n := rad c z
  change pt c z ^ 2 ∉ ({0,4} : Set ℂ)
  rintro (e | e)
  · have f : pt c z = 0 := by by_contra k; exact pow_ne_zero 2 k e
    rw [f] at n
    simp at n
    exact h.1.ne n
  · change pt c z ^ 2 = 4 at e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show pt c z ^ 2 = (2 : ℂ) ^ 2 by rw [e]; norm_num) with k | k
    · rw [k, show (2 : ℂ) - 1 = 1 by norm_num, normSq_one] at n
      exact h.1.ne n
    · rw [k, show -(2 : ℂ) - 1 = -3 by norm_num] at n
      norm_num [normSq_apply] at n
      have k2 := h.2
      rw [normSq_apply] at k2
      linarith

def curve (c : ℂ) (h : Good c) : Loop U :=
  ⟨fun z => ⟨pt c z ^ 2, valid h z⟩, by unfold pt; fun_prop⟩

lemma speed {c : ℂ} (h : Good c) (z : Circle) (p : U) :
    velocity 𝓘(ℝ, ℂ) (curve c h) z p = 2 * pt c z * ((pt c z - 1) * I) := by
  change deriv (fun t : ℝ => (1 + c * ((z : ℂ) * exp (t * I))) ^ 2) 0 = _
  have D := ((((((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const I).cexp.const_mul
    (z : ℂ)).const_mul c).const_add 1).fun_pow 2)
  rw [D.deriv]
  simp only [pt, ofReal_zero, zero_mul, exp_zero, ofReal_one, one_mul, mul_one,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

lemma regular {c : ℂ} (h : Good c) : ImmersedLoop 𝓘(ℝ, ℂ) (curve c h) := by
  constructor
  · apply (ContMDiff.subtypeVal_comp_iff U _).mp
    rw [contMDiff_iff_contDiff]
    change ContDiff ℝ ∞ (fun t : ℝ => (1 + c * exp (ofRealCLM t * I)) ^ 2)
    fun_prop
  · intro z
    rw [speed]
    have hz : pt c z ≠ 0 := fun e => valid h z (Or.inl (by rw [e]; norm_num))
    have hw : pt c z - 1 ≠ 0 := by
      intro e
      have k := rad c z
      rw [e, map_zero] at k
      linarith [h.1]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hz) (mul_ne_zero hw I_ne_zero)

lemma g2 : Good 2 := by norm_num [Good, normSq_apply]

def a (z : Circle) : ℂ := 1 + 2 * (z : ℂ)

lemma norm_a (z : Circle) : ‖a z - 1‖ = 2 := by
  simp [a, Circle.norm_coe]

lemma a_zero (z : Circle) : a z ≠ 0 := by
  intro h
  have := norm_a z
  norm_num [h] at this

def eight : Loop U := curve 2 g2

lemma turn_a : Turn a tau := by
  have h := turn_circle.smaller (by fun_prop) (g := fun _ => 1) continuous_const
    (by intro z; norm_num [norm_mul, Circle.norm_coe])
  unfold a
  simpa only [add_comm] using h

lemma turn_minus : Turn (fun z => a z - 2) tau := by
  have h := turn_circle.smaller (by fun_prop) (g := fun _ => -1) continuous_const
    (by intro z; norm_num [norm_mul, Circle.norm_coe])
  convert h using 1
  funext z
  unfold a
  ring

lemma turn_plus : Turn (fun z => a z + 2) 0 := by
  have h := (turn_const 3 (by norm_num)).smaller continuous_const
    (g := fun z => 2 * (z : ℂ)) (by fun_prop) (by intro z; norm_num [norm_mul, Circle.norm_coe])
  convert h using 1
  funext z
  unfold a
  ring

/- 提升整个自由同伦，使关于 0、2 和 −2 的三个增量都对应同一条提升曲线。 -/
lemma lift_loop {b : Loop U} (h : loopClass b = loopClass eight) :
    ∃ w : Circle → ℂ, Continuous w ∧ (∀ z, w z ^ 2 = (b z : ℂ)) ∧
      Turn w tau ∧ Turn (fun z => w z - 2) tau ∧ Turn (fun z => w z + 2) 0 := by
  obtain ⟨F⟩ : ContinuousMap.Homotopic eight b := Quotient.exact h.symm
  have avoid (p : unitInterval × Circle) : (F p : ℂ) ≠ 0 ∧ (F p : ℂ) ≠ 4 := by
    have r : (F p : ℂ) ∉ ({0,4} : Set ℂ) := (F p).property
    simpa using r
  let B : C(unitInterval × Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨F p, (avoid p).1⟩, by fun_prop⟩
  let A : C(Circle, {z : ℂ // z ≠ 0}) := ⟨fun z => ⟨a z, a_zero z⟩, by unfold a; fun_prop⟩
  let cov := isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)
  have hB (z : Circle) : B (0,z) = (⟨(A z : ℂ) ^ 2, pow_ne_zero 2 (A z).property⟩ :
      {z : ℂ // z ≠ 0}) := Subtype.ext (congrArg (fun x : U => (x : ℂ)) (F.apply_zero z))
  let L := cov.liftHomotopy B A hB
  let G := fun p => (L p : ℂ)
  have cG : Continuous G := by unfold G; fun_prop
  have G0 (z : Circle) : G (0,z) = a z :=
    congrArg Subtype.val (cov.liftHomotopy_zero B A hB z)
  have sq (p) : G p ^ 2 = (F p : ℂ) :=
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts B A hB) p)
  have ne (p) : G p ^ 2 ≠ 4 := (sq p).symm ▸ (avoid p).2
  refine ⟨fun z => G (1,z), by fun_prop, fun z => by rw [sq, F.apply_one],
    turn_a.deform G cG (fun p => (L p).property) G0 (fun _ => rfl), ?_, ?_⟩
  · refine turn_minus.deform (fun p => G p - 2) (by fun_prop) (fun p e => ne p ?_)
      (fun z => by rw [G0]) (fun _ => rfl)
    rw [sub_eq_zero.mp e]; norm_num
  · refine turn_plus.deform (fun p => G p + 2) (by fun_prop) (fun p e => ne p ?_)
      (fun z => by rw [G0]) (fun _ => rfl)
    rw [eq_neg_of_add_eq_zero_left e]; norm_num

lemma no_simple : ¬ ∃ b : Loop U, loopClass b = loopClass eight ∧ Topology.IsEmbedding b := by
  rintro ⟨b, hb, he⟩
  obtain ⟨w, hw, sq, t, _, _⟩ := lift_loop hb
  obtain ⟨s, r, e⟩ := t.opposite hw
  have eq : b s = b r := by
    apply Subtype.ext
    rw [← sq, ← sq, eq_neg_of_add_eq_zero_left e, neg_sq]
  have hsr := he.injective eq
  subst r
  have nz : (b s : ℂ) ≠ 0 := fun k => (b s).property (Or.inl k)
  apply nz
  rw [← sq, show w s = 0 by linear_combination e / 2, zero_pow (by decide : 2 ≠ 0)]

/- 若提升曲线避开反射圆 |z+1|=2，就只能完全在圆内或完全在圆外。
圆内情形与关于 2 的绕数矛盾。圆外情形下，可将 0 与 −2 都移到 −1 而不经过曲线。 -/
lemma meets {b : Loop U} (hb : loopClass b = loopClass eight) :
    ¬ Disjoint (range b) (range eight) := by
  intro hd
  obtain ⟨w, hw, sq, t, tm, tp⟩ := lift_loop hb
  have avoid (z : Circle) : ‖w z + 1‖ ≠ 2 := by
    intro h
    let s : Circle := ⟨-(w z + 1) / 2, by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_div, norm_neg, h, Complex.norm_ofNat]; norm_num⟩
    have e : a s = -w z := by
      change 1 + 2 * (-(w z + 1) / 2) = -w z
      ring
    apply Set.disjoint_left.mp hd (mem_range_self (f := b) z)
    refine ⟨s, Subtype.ext ?_⟩
    change a s ^ 2 = (b z : ℂ)
    rw [e, neg_sq, sq]
  by_cases hin : ∀ z, ‖w z + 1‖ < 2
  · have k := (turn_const (-3) (by norm_num)).smaller continuous_const
      (g := fun z => w z + 1) (by fun_prop) (fun z => by
        rw [norm_neg, Complex.norm_ofNat]; linarith [hin z])
    have eq : (fun z => (-3 : ℂ) + (w z + 1)) = fun z => w z - 2 := by funext z; ring
    rw [eq] at k
    exact tau_ne (tm.unique k)
  push Not at hin
  obtain ⟨u, hu⟩ := hin
  have hout (z) : 2 < ‖w z + 1‖ := by
    by_contra! hz
    obtain ⟨v, hv⟩ := intermediate_value_univ z u
      (f := fun r => ‖w r + 1‖) (by fun_prop) (show (2 : ℝ) ∈ Icc _ _ from ⟨hz, hu⟩)
    exact avoid v hv
  have big (z) : 1 < ‖w z + 2‖ := by
    have h := norm_sub_le (w z + 2) 1
    rw [show w z + 2 - 1 = w z + 1 by ring, norm_one] at h
    linarith [hout z]
  have k := tp.smaller (by fun_prop) (g := fun _ => -1) continuous_const
    (fun z => by rw [norm_neg, norm_one]; exact big z)
  have eq : (fun z => w z + 2 + -1) = fun z => w z + 1 := by funext z; ring
  rw [eq] at k
  have k' := k.smaller (by fun_prop) (g := fun _ => -1) continuous_const
    (fun z => by rw [norm_neg, norm_one]; linarith [hout z])
  simp only [add_neg_cancel_right] at k'
  exact tau_ne (t.unique k')

lemma orient : OrientedCharts 𝓘(ℝ, ℂ) U := by
  intro i j p _ _
  have E : (extChartAt 𝓘(ℝ, ℂ) j ∘ (extChartAt 𝓘(ℝ, ℂ) i).symm) =ᶠ[nhds (p : ℂ)] id := by
    filter_upwards [U.isOpen.mem_nhds p.property] with z hz
    have k := (chartAt ℂ i).left_inv (x := (⟨z,hz⟩ : U)) (by trivial)
    exact congrArg (fun x : U => (x : ℂ)) k
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ, show extChartAt 𝓘(ℝ, ℂ) i p = (p : ℂ) from rfl, E.fderiv_eq, fderiv_id]
  change 0 < (LinearMap.id : ℂ →ₗ[ℝ] ℂ).det
  simp

lemma vel (z : Circle) (p : U) :
    velocity 𝓘(ℝ, ℂ) eight z p = 2 * a z * ((a z - 1) * I) := speed g2 z p

/- 双点的两个原像对应原圆与反射圆的交点，即 ±√3 i。 -/
def q : ℂ := (Real.sqrt 3 : ℂ) * I

lemma q_norm : normSq q = 3 := by
  simp [q, normSq_apply, ← pow_two, Real.sq_sqrt]

lemma q_ne : q ≠ 0 := by
  intro h
  have := q_norm
  norm_num [h] at this

lemma q_on (v : ℂ) (hv : v = q ∨ v = -q) : ∃ z, a z = v := by
  have re : v.re = 0 := by rcases hv with rfl | rfl <;> simp [q]
  have nv : normSq v = 3 := by rcases hv with rfl | rfl <;> simp [q_norm]
  have nd : ‖v - 1‖ = 2 := by
    have k := normSq_sub v 1
    rw [normSq_eq_norm_sq, nv, normSq_one] at k
    simp [re] at k
    nlinarith [norm_nonneg (v - 1)]
  refine ⟨⟨(v - 1) / 2, mem_sphere_zero_iff_norm.mpr ?_⟩, ?_⟩
  · rw [norm_div, nd, Complex.norm_ofNat]; norm_num
  · change 1 + 2 * ((v - 1) / 2) = v
    ring

lemma a_inj : Function.Injective a := by
  intro z w h
  unfold a at h
  exact Circle.ext (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (add_left_cancel h))

lemma unique_cross {u v : Circle} (hne : u ≠ v) (he : eight u = eight v) :
    (a u = q ∧ a v = -q) ∨ (a u = -q ∧ a v = q) := by
  have h : a u ^ 2 = a v ^ 2 := congrArg (fun x : U => (x : ℂ)) he
  have e : a v = -a u :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp h.symm).resolve_left (fun k => hne (a_inj k.symm))
  have n (z : Circle) : normSq (a z - 1) = 4 := by
    rw [normSq_eq_norm_sq, norm_a]; norm_num
  have n1 := n u
  have n2 := n v
  rw [e] at n2
  simp only [normSq_sub, normSq_neg, map_one, mul_one, neg_re] at n1 n2
  have hr : (a u).re = 0 := by linarith
  have nn : normSq (a u) = 3 := by linarith
  have hi : (a u).im ^ 2 = q.im ^ 2 := by
    have nq := q_norm
    have qr : q.re = 0 := by simp [q]
    rw [normSq_apply, hr] at nn
    rw [normSq_apply, qr] at nq
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with k | k
  · have eq : a u = q := Complex.ext (by simp [hr, q]) k
    exact Or.inl ⟨eq, by rw [e, eq]⟩
  · have eq : a u = -q := Complex.ext (by simp [hr, q]) (by rw [neg_im, k])
    exact Or.inr ⟨eq, by rw [e, eq, neg_neg]⟩

lemma transverse :
    crossingDet (2 * q * ((q - 1) * I)) (2 * -q * ((-q - 1) * I)) ≠ 0 := by
  have e : crossingDet (2 * q * ((q - 1) * I)) (2 * -q * ((-q - 1) * I)) =
      -8 * Real.sqrt 3 ^ 3 := by
    simp [crossingDet, q, mul_re, mul_im]
    ring
  rw [e]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by positivity))

lemma figure : IsFigureEight 𝓘(ℝ, ℂ) eight := by
  obtain ⟨s, hs⟩ := q_on q (.inl rfl)
  obtain ⟨t, ht⟩ := q_on (-q) (.inr rfl)
  refine ⟨by rw [ModelWithCorners.interior_eq_univ]; exact subset_univ _, regular g2,
    s, t, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h, ht] at hs
    exact q_ne (by linear_combination -hs / 2)
  · apply Subtype.ext
    change a s ^ 2 = a t ^ 2
    rw [hs, ht, neg_sq]
  · rw [vel, vel, hs, ht]
    exact transverse
  · intro u v huv e
    rcases unique_cross huv e with ⟨h,k⟩ | ⟨h,k⟩
    · exact .inl ⟨a_inj (h.trans hs.symm), a_inj (k.trans ht.symm)⟩
    · exact .inr ⟨a_inj (h.trans ht.symm), a_inj (k.trans hs.symm)⟩

/- 计算括号时选取半径平方分别为 4 和 8 的两个圆。变动复系数给出旋转和伸缩。 -/
lemma same {c d : ℂ} {h : Good c} {k : Good d}
    (F : unitInterval → ℂ) (hc : Continuous F) (hg : ∀ t, Good (F t))
    (e : F 0 = c) (f : F 1 = d) : loopClass (curve c h) = loopClass (curve d k) := by
  apply Quotient.sound
  change ContinuousMap.Homotopic _ _
  exact ⟨{ toFun := fun p => (⟨pt (F p.1) p.2 ^ 2, valid (hg _) _⟩ : U)
           continuous_toFun := by unfold pt; fun_prop
           map_zero_left := fun z => Subtype.ext (show pt (F 0) z ^ 2 = pt c z ^ 2 by rw [e])
           map_one_left := fun z => Subtype.ext (show pt (F 1) z ^ 2 = pt d z ^ 2 by rw [f]) }⟩

def ca : ℂ := 2 * I
def cb : ℂ := -2 - 2 * I
lemma ra : normSq ca = 4 := by norm_num [ca, normSq_apply]
lemma rb : normSq cb = 8 := by norm_num [cb, normSq_apply]
lemma ga : Good ca := by norm_num [Good, ra]
lemma gb : Good cb := by norm_num [Good, rb]

abbrev A := curve ca ga
abbrev B := curve cb gb

lemma Aclass : loopClass A = loopClass eight := by
  change loopClass A = loopClass (curve 2 g2)
  refine same (fun t => 2 * I + (t.val : ℂ) * (2 - 2 * I)) (by fun_prop) ?_
    (by simp [ca]) (by simp)
  intro t
  simp [Good, normSq_apply]
  constructor <;> nlinarith [sq_nonneg (2 * t.val - 1), t.property.1, t.property.2]

lemma Bclass : loopClass B = loopClass eight := by
  change loopClass B = loopClass (curve 2 g2)
  have k : Good (-2 * I) := by norm_num [Good, normSq_apply]
  trans loopClass (curve _ k)
  · refine same (fun t => -2 - 2 * I + 2 * (t.val : ℂ)) (by fun_prop) ?_
      (by simp [cb]) (by simp; ring)
    intro t
    simp [Good, normSq_apply]
    constructor <;> nlinarith [t.property.1, t.property.2]
  · refine same (fun t => -2 * I + (t.val : ℂ) * (2 + 2 * I)) (by fun_prop) ?_
      (by simp) (by simp)
    intro t
    simp [Good, normSq_apply]
    constructor <;> nlinarith [sq_nonneg (2 * t.val - 1), t.property.1, t.property.2]

def j : Circle := ⟨-I, mem_sphere_zero_iff_norm.mpr (by simp)⟩
lemma j_coe : (j : ℂ) = -I := rfl

lemma a1 : pt ca 1 = 1 + 2 * I := by simp [pt, ca]
lemma b1 : pt cb 1 = -(1 + 2 * I) := by simp [pt, cb]; ring
lemma a2 : pt ca (-1) = 1 - 2 * I := by simp [pt, ca]; ring
lemma b2 : pt cb j = -(1 - 2 * I) := by
  apply Complex.ext <;> norm_num [pt, cb, j_coe, mul_re, mul_im]

def first : intersections A B := ⟨(1,1), by
  apply Subtype.ext
  change pt ca 1 ^ 2 = pt cb 1 ^ 2
  rw [a1, b1, neg_sq]⟩
def second : intersections A B := ⟨(-1,j), by
  apply Subtype.ext
  change pt ca (-1) ^ 2 = pt cb j ^ 2
  rw [a2, b2, neg_sq]⟩

lemma diff : (1 : Circle) ≠ -1 := by
  intro e
  have k := congrArg (fun z : Circle => (z : ℂ)) e
  norm_num at k

lemma diff' : (1 : Circle) ≠ j := by
  intro e
  have k := congrArg (fun z : Circle => (z : ℂ).re) e
  norm_num [j_coe] at k

lemma inj {c : ℂ} (hc : Good c) : Function.Injective (pt c) := by
  have k : c ≠ 0 := by
    intro h
    rw [h] at hc
    norm_num [Good] at hc
  intro u v h
  unfold pt at h
  exact Circle.ext (mul_left_cancel₀ k (add_left_cancel h))

lemma classify {s t : Circle} (he : A s = B t) :
    (s = 1 ∧ t = 1) ∨ (s = -1 ∧ t = j) := by
  have h : pt ca s ^ 2 = pt cb t ^ 2 := congrArg (fun x : U => (x : ℂ)) he
  have n := (rad ca s).trans ra
  have m := (rad cb t).trans rb
  have e : pt cb t = -pt ca s := by
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp h.symm).resolve_left (fun k => ?_)
    rw [k, n] at m
    norm_num at m
  rw [e] at m
  simp only [normSq_sub, normSq_neg, map_one, mul_one, neg_re] at n m
  have hr : (pt ca s).re = 1 := by linarith
  have nn : normSq (pt ca s) = 5 := by linarith
  rw [normSq_apply, hr] at nn
  have hi : (pt ca s).im ^ 2 = 2 ^ 2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with k | k
  · have eq : pt ca s = 1 + 2 * I := by apply Complex.ext <;> norm_num [hr, k]
    exact .inl ⟨inj ga (eq.trans a1.symm), inj gb (by rw [e, eq, b1])⟩
  · have eq : pt ca s = 1 - 2 * I := by apply Complex.ext <;> norm_num [hr, k]
    exact .inr ⟨inj ga (eq.trans a2.symm), inj gb (by rw [e, eq, b2])⟩

def detAt (s t : Circle) :=
  crossingDet (velocity 𝓘(ℝ, ℂ) A s (A s)) (velocity 𝓘(ℝ, ℂ) B t (A s))

lemma det1 : detAt 1 1 = -80 := by
  unfold detAt A B
  rw [speed, speed, a1, b1]
  norm_num [crossingDet, mul_re, mul_im]

lemma det2 : detAt (-1) j = 80 := by
  unfold detAt A B
  rw [speed, speed, a2, b2]
  norm_num [crossingDet, mul_re, mul_im]

lemma generic : GenericPair 𝓘(ℝ, ℂ) A B := by
  refine ⟨regular ga, regular gb, by simp [ModelWithCorners.interior_eq_univ],
    by simp [ModelWithCorners.interior_eq_univ], ?_⟩
  rintro ⟨s,t⟩ (e : A s = B t)
  change detAt s t ≠ 0 ∧ (∀ u, A u = A s → u = s) ∧ (∀ v, B v = B t → v = t)
  have k := classify e
  refine ⟨?_, ?_, ?_⟩
  · rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [det1, det2]
  · intro u h
    have := classify (h.trans e)
    have := diff'
    grind
  · intro v h
    have := classify (e.trans h.symm)
    have := diff
    grind

/- 在映射空间中拼接路径，然后逐点求值，得到环路乘积之间的自由同伦。 -/
lemma evaluate {P Q : Loop C(unitInterval, U)} {s t : Circle} (h : P 1 = Q 1)
    {a b : Loop U} (e : a s = b t) (u : unitInterval)
    (hp : ∀ z, P z u = a (s * z)) (hq : ∀ z, Q z u = b (t * z)) (z : Circle) :
    joinedLoop P Q 1 1 h z u = joinedLoop a b s t e z := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let r := projIcc 0 1 zero_le_one
    ((AddCircle.equivIco 1 0 ((AddCircle.homeomorphCircle one_ne_zero).symm z)).val)
  change ((basedLoop P 1).trans ((basedLoop Q 1).cast h h) r) u =
    (basedLoop a s).trans ((basedLoop b t).cast e e) r
  rw [Path.trans_apply, Path.trans_apply]
  split
  · simp only [basedLoop, Path.coe_mk_mk, one_mul, hp]
  · simp only [Path.cast_coe, basedLoop, Path.coe_mk_mk, one_mul, hq]

/- 在提升空间中移动交点，从 1+2i 沿直线走到 −1+2i。
两个圆始终分别经过移动点及其相反数，平方后可以在该点相接。 -/
def pcoef (u : unitInterval) : ℂ := 2 * I - 2 * (u.val : ℂ)
def qcoef (u : unitInterval) : ℂ := -2 - 2 * I + 2 * (u.val : ℂ)

lemma gp (u) : Good (pcoef u) := by
  simp [Good, pcoef, normSq_apply]
  constructor <;> nlinarith [u.property.1, u.property.2]

lemma gq (u) : Good (qcoef u) := by
  simp [Good, qcoef, normSq_apply]
  constructor <;> nlinarith [u.property.1, u.property.2]

def family (f : unitInterval → ℂ) (hf : Continuous f) (hg : ∀ u, Good (f u)) :
    Loop C(unitInterval, U) :=
  ContinuousMap.curry (⟨fun p => (⟨pt (f p.2) p.1 ^ 2, valid (hg _) _⟩ : U),
    by unfold pt; fun_prop⟩ : C(Circle × unitInterval, U))

lemma products :
    loopClass (joinedLoop A B 1 1 first.property) =
    loopClass (joinedLoop B A j (-1) second.property.symm) := by
  let P := family pcoef (by unfold pcoef; fun_prop) gp
  let Q := family qcoef (by unfold qcoef; fun_prop) gq
  have base : P 1 = Q 1 := by
    apply ContinuousMap.ext
    intro u
    apply Subtype.ext
    change pt (pcoef u) 1 ^ 2 = pt (qcoef u) 1 ^ 2
    apply sq_eq_sq_iff_eq_or_eq_neg.mpr
    right
    simp [pt, pcoef, qcoef]
    ring
  have p0 (z) : P z 0 = A (1 * z) := by
    apply Subtype.ext
    change pt (pcoef 0) z ^ 2 = pt ca (1 * z) ^ 2
    simp [pcoef, ca]
  have q0 (z) : Q z 0 = B (1 * z) := by
    apply Subtype.ext
    change pt (qcoef 0) z ^ 2 = pt cb (1 * z) ^ 2
    simp [qcoef, cb]
  have p1 (z) : P z 1 = B (j * z) := by
    apply Subtype.ext
    change pt (pcoef 1) z ^ 2 = pt cb (j * z) ^ 2
    have k : pcoef 1 = cb * (j : ℂ) := by
      apply Complex.ext <;> norm_num [pcoef, cb, j_coe, mul_re, mul_im]
    simp only [pt, k, Circle.coe_mul, mul_assoc]
  have q1 (z) : Q z 1 = A (-1 * z) := by
    apply Subtype.ext
    change pt (qcoef 1) z ^ 2 = pt ca (-1 * z) ^ 2
    simp [pt, qcoef, ca]
    ring
  apply Quotient.sound
  change ContinuousMap.Homotopic _ _
  exact ⟨{ toFun := fun p => joinedLoop P Q 1 1 base p.2 p.1
           continuous_toFun := by fun_prop
           map_zero_left := evaluate base (s := 1) (t := 1) (a := A) (b := B) first.property 0 p0 q0
           map_one_left := evaluate base (s := j) (t := -1) (a := B) (b := A)
             second.property.symm 1 p1 q1 }⟩

abbrev T := AddCircle (1 : ℝ)
abbrev unitHomeo : T ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

lemma at_time {p : U} (γ : Path p p) (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
    closePath γ (unitHomeo (r : T)) = γ ⟨r, hr.1, hr.2.le⟩ := by
  let h : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let f : ℝ → U := fun x => γ (projIcc 0 1 zero_le_one x)
  change AddCircle.liftIco 1 0 f (unitHomeo.symm (unitHomeo (r : T))) = _
  rw [Homeomorph.symm_apply_apply, AddCircle.liftIco_zero_coe_apply hr]
  unfold f
  congr 1
  exact projIcc_of_mem zero_le_one ⟨hr.1,hr.2.le⟩


lemma half {a b : Loop U} {s t : Circle} (e : a s = b t) (r : ℝ)
    (h0 : 0 ≤ r) (h1 : r < 1/2) :
    joinedLoop a b s t e (unitHomeo ((↑(r + 1/2 : ℝ)) : T)) =
    joinedLoop b a t s e.symm (unitHomeo (r : T)) := by
  unfold joinedLoop
  rw [at_time _ _ ⟨by linarith, by linarith⟩, at_time _ _ ⟨h0, by linarith⟩,
    Path.trans_apply, Path.trans_apply]
  simp only [Path.cast_coe, dif_pos h1.le]
  split
  · rename_i k
    have hr : r = 0 := by linarith
    simp [basedLoop, hr, e]
  · congr 1
    apply Subtype.ext
    dsimp
    ring

/- 将参数平移半圈，交换两个有共同基点的环路的拼接顺序。 -/
lemma cyclic {a b : Loop U} {s t : Circle} (e : a s = b t) :
    loopClass (joinedLoop a b s t e) = loopClass (joinedLoop b a t s e.symm) := by
  let h : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let F := fun p : unitInterval × Circle => joinedLoop a b s t e
    (unitHomeo (unitHomeo.symm p.2 + (↑(p.1.val / 2) : T)))
  have hc : Continuous F := by
    have hh : Continuous (fun x : ℝ => (x : T)) := AddCircle.continuous_mk' 1
    unfold F
    fun_prop
  apply Quotient.sound
  change ContinuousMap.Homotopic _ _
  refine ⟨{ toFun := F, continuous_toFun := hc, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro z
    simp [F]
  intro z
  let r := (AddCircle.equivIco 1 0 (unitHomeo.symm z)).val
  have hr : r ∈ Ico (0 : ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIco 1 0 (unitHomeo.symm z)).property
  have hz : (r : T) = unitHomeo.symm z := AddCircle.coe_equivIco
  have ez : unitHomeo (r : T) = z := by rw [hz, Homeomorph.apply_symm_apply]
  change joinedLoop a b s t e (unitHomeo (unitHomeo.symm z + (↑(1 / 2 : ℝ) : T))) = _
  rw [← hz, ← AddCircle.coe_add]
  conv => rhs; rw [← ez]
  by_cases k : r < 1/2
  · exact half e r hr.1 k
  have eq : (↑(r + 1/2 : ℝ) : T) = (↑(r - 1/2 : ℝ) : T) := by
    rw [show r + 1/2 = r - 1/2 + 1 by ring, AddCircle.coe_add,
      AddCircle.coe_period, add_zero]
  rw [eq]
  have b' := half e.symm (r - 1/2) (by linarith) (by linarith [hr.2])
  rw [sub_add_cancel] at b'
  exact b'.symm

/- 两个交点给出同一个自由同伦类，行列式分别为 −80 和 80。 -/
lemma bracket : GoldmanBracketZero 𝓘(ℝ, ℂ) (loopClass eight) (loopClass eight) := by
  classical
  refine ⟨A, B, Aclass, Bclass, generic, {first,second}, ?_, ?_⟩
  · rintro ⟨⟨s,t⟩, h⟩
    rcases classify (s := s) (t := t) h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ne : first ≠ second := fun h => diff (congrArg (fun x : intersections A B => x.val.1) h)
  rw [Finset.sum_pair ne]
  change Finsupp.single (loopClass (joinedLoop A B 1 1 first.property))
      (if 0 < detAt 1 1 then (1 : ℤ) else -1) +
    Finsupp.single (loopClass (joinedLoop A B (-1) j second.property))
      (if 0 < detAt (-1) j then (1 : ℤ) else -1) = 0
  rw [products, cyclic (a := A) (b := B) (s := -1) (t := j) second.property,
    det1, det2, ← Finsupp.single_add]
  norm_num

end Counterexample
open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431502_c2.main) := by
  intro h
  obtain ⟨b, hb, hd⟩ := (h ℂ 𝓘(ℝ, ℂ) U orient eight (loopClass eight)
    figure no_simple).mp bracket
  exact meets hb hd

end
