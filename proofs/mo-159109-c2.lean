import OMAStatements.S_mo_159109_c2
open OMA.S_mo_159109_c2 Real Filter Topology MeasureTheory
/-!
五维反例。坐标依次为 x, y, z, w, h。时钟 x 趋于零时，(y,z) 仍能旋转无穷多圈。
在半径小于 4 的区域，横向坐标 w 每圈回到初始相位时趋于零，尽管该相位
可以满足 B = y - z - 4 > 0。此时极限平衡点沿 w 方向有正特征值。
第五个坐标 h 的下降项吸收 V 的混合项，且 h 沿这些轨道有有限极限。
-/
noncomputable section
namespace Spiral

abbrev E := State 5

def B (y z : ℝ) := y - z - 4

def F (p : E) : E :=
  (1 + p 0 ^ 2)⁻¹ • ![-(p 0 ^ 2), -p 0 * p 2, p 0 * p 1,
    B (p 1) (p 2) * p 3, -(p 0 ^ 2) * (1 + ((p 1 + p 2) * p 3)^2)]

def V (p : E) := p 4 - B (p 1) (p 2)^3 * p 3^2 / 2

lemma smooth : ContDiff ℝ 1 F := by
  unfold F B
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp <;> fun_prop (disch := intro x; positivity)

lemma vd : Differentiable ℝ V := by unfold V B; fun_prop

lemma directional {G : E → ℝ} (hg : Differentiable ℝ G) (p v : E) :
    HasDerivAt (fun t : ℝ => G (p + t • v)) (fderiv ℝ G p v) 0 := by
  have h : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have hh := (hg _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  simp only [zero_smul, add_zero] at hh
  exact hh

lemma coord (p v : E) (i : Fin 5) :
    HasDerivAt (fun t : ℝ => (p + t • v) i) (v i) 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (p i)

lemma descent (p : E) (hp : F p ≠ 0) : fderiv ℝ V p (F p) < 0 := by
  have h := coord p (F p)
  have d := (h 4).sub (((((h 1).sub (h 2)).sub_const 4).pow 3 |>.mul
    ((h 3).pow 2)).div_const 2)
  rw [(directional vd p (F p)).unique d]
  have hn : p 0 ≠ 0 ∨ B (p 1) (p 2) * p 3 ≠ 0 := by
    by_contra! h0
    apply hp
    ext i
    fin_cases i <;> simp [F, h0.1, h0.2]
  simp [F]
  generalize hb : B (p 1) (p 2) = b at *
  unfold B at hb
  rw [hb]
  field_simp
  have hs : 0 < p 0 ^ 2 + (b^2 * p 3)^2 := by
    rcases hn with hn | hn
    · positivity
    · obtain ⟨_, _⟩ := mul_ne_zero_iff.mp hn
      positivity
  nlinarith [sq_nonneg (p 0 * ((p 1 + p 2) * p 3) - b^2 * p 3),
    sq_nonneg (p 0 * ((p 1 + p 2) * p 3))]

lemma unstable (y z l : ℝ) (hb : 0 < B y z) : Unstable F ![0,y,z,0,l] := by
  let p : E := ![0,y,z,0,l]
  let v : E := ![0,0,0,1,0]
  refine ⟨?_, B y z, 0, v, 0, hb, Or.inl ?_, ?_, by simp⟩
  · ext i; fin_cases i <;> simp [F]
  · intro he
    simpa [v] using congrFun he 3
  · have hd := (smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (show HasDerivAt (fun t : ℝ => p + t • v) v 0 by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p)
    simp only [zero_smul, add_zero] at hd
    apply hd.unique
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [F, p, v] <;>
      first | simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
            | simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (B y z)

lemma plane (p : E) (h : p 0 = 0) : ∃ γ, Orbit F p γ := by
  refine ⟨fun t => ![0,p 1,p 2,p 3 * exp (B (p 1) (p 2) * t),p 4], ?_, ?_⟩
  · ext i; fin_cases i <;> simp [h]
  · intro t
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [F] <;> try exact hasDerivAt_const _ _
    convert (((hasDerivAt_id' t).const_mul (B (p 1) (p 2))).exp.const_mul (p 3)) using 1 <;> try rfl
    ring


/- 用角度 u 参数化非零 x 的轨道，s 为 x 的符号，r 为初始角度参数。
   T 把 u 换成真实时间，U 是其逆。A 是横向增长率对时间的原函数。 -/
def Y (p : E) (r u : ℝ) := p 1 * cos (u-r) - p 2 * sin (u-r)
def Z (p : E) (r u : ℝ) := p 1 * sin (u-r) + p 2 * cos (u-r)
def A (p : E) (s r u : ℝ) := s * exp u * (Y p r u - 4)
def W (p : E) (s r u : ℝ) := p 3 * exp (A p s r u - A p s r r)
def D (p : E) (s r u : ℝ) :=
  -s * exp (-u) * (1 + ((Y p r u + Z p r u) * W p s r u)^2)
def H (p : E) (s r u : ℝ) := p 4 + ∫ v in r..u, D p s r v
def P (p : E) (s r u : ℝ) : E :=
  ![s * exp (-u), Y p r u, Z p r u, W p s r u, H p s r u]
def T (s r u : ℝ) := s * 2 * (sinh u - sinh r)
def U (s r t : ℝ) := arsinh (t / (s * 2) + sinh r)

lemma dh (p : E) (s r u : ℝ) : HasDerivAt (H p s r) (D p s r u) u := by
  have hc : Continuous (D p s r) := by unfold D W A Y Z; fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable r u)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

lemma drift (p : E) (s r u : ℝ) (hs : s^2 = 1) :
    HasDerivAt (P p s r) ((s * 2 * cosh u) • F (P p s r u)) u := by
  have dy : HasDerivAt (Y p r) (-Z p r u) u := by
    unfold Y Z
    convert ((((hasDerivAt_id' u).sub_const r).cos.const_mul (p 1)).sub
      (((hasDerivAt_id' u).sub_const r).sin.const_mul (p 2))) using 1 <;> try rfl
    ring
  have dz : HasDerivAt (Z p r) (Y p r u) u := by
    unfold Y Z
    convert ((((hasDerivAt_id' u).sub_const r).sin.const_mul (p 1)).add
      (((hasDerivAt_id' u).sub_const r).cos.const_mul (p 2))) using 1 <;> try rfl
    ring
  have dw : HasDerivAt (W p s r) (s * exp u * B (Y p r u) (Z p r u) * W p s r u) u := by
    unfold W
    convert (((((Real.hasDerivAt_exp u).const_mul s).fun_mul (dy.sub_const 4)).sub_const
      (A p s r r)).exp.const_mul (p 3)) using 1 <;> try rfl
    unfold A B
    ring
  have he : s * 2 * cosh u * (1 + (s * exp (-u))^2)⁻¹ = s * exp u := by
    rw [mul_pow, hs, Real.cosh_eq, Real.exp_neg]
    field_simp
  unfold F
  rw [smul_smul]
  change HasDerivAt _ ((s * 2 * cosh u * (1 + (s * exp (-u))^2)⁻¹) • _) _
  rw [he]
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp [P]
  · convert ((hasDerivAt_id' u).neg.exp.const_mul s) using 1 <;> try rfl
    simp only [Pi.neg_apply]; rw [exp_neg]; field_simp; grind
  · convert dy using 1 <;> try rfl
    rw [exp_neg]; field_simp; grind
  · convert dz using 1 <;> try rfl
    rw [exp_neg]; field_simp; grind
  · convert dw using 1 <;> try rfl
    ring
  · convert dh p s r u using 1 <;> try rfl
    unfold D
    rw [exp_neg]; field_simp; grind

lemma orbit (p : E) (s r : ℝ) (hs : s^2 = 1) (hx : p 0 = s * exp (-r)) :
    Orbit F p (P p s r ∘ U s r) := by
  have sn : s ≠ 0 := by grind
  constructor
  · ext i
    fin_cases i <;> simp [P,U,Y,Z,W,H,hx]
  · intro t
    have du : HasDerivAt (U s r) ((cosh (U s r t))⁻¹ * (1 / (s*2))) t := by
      unfold U
      rw [cosh_arsinh]
      exact (hasDerivAt_arsinh _).comp t (((hasDerivAt_id' t).div_const (s*2)).add_const _)
    have dd := (drift p s r (U s r t) hs).scomp t du
    rw [smul_smul, show (cosh (U s r t))⁻¹ * (1 / (s*2)) * (s*2*cosh (U s r t)) = 1 by
      have := cosh_pos (U s r t)
      field_simp, one_smul] at dd
    exact dd

lemma complete (p : E) : ∃ γ, Orbit F p γ := by
  rcases lt_trichotomy (p 0) 0 with h|h|h
  · exact ⟨_, orbit p (-1) (-log (-p 0)) (by norm_num) (by rw [neg_neg, exp_log (neg_pos.mpr h)]; ring)⟩
  · exact plane p h
  · exact ⟨_, orbit p 1 (-log (p 0)) (by norm_num) (by simp [exp_log h])⟩

/- H 单调递减，而 H - k exp(-u) 单调递增，因而 H 在正向有下界。 -/
lemma hlim (p : E) (r : ℝ) (hp : p 1 ^ 2 + p 2 ^ 2 < 16) :
    ∃ l, Tendsto (H p 1 r) atTop (𝓝 l) := by
  let c := p 3 * exp (-A p 1 r r)
  let k := 1 + 32 * c^2
  have hk : 0 ≤ k := by unfold k; positivity
  have hanti : Antitone (H p 1 r) := by
    apply antitone_of_deriv_nonpos (fun x => (dh p 1 r x).differentiableAt)
    intro x
    rw [(dh p 1 r x).deriv]
    unfold D
    exact mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (by positivity)
  have hm : Monotone (fun u => H p 1 r u - k * exp (-u)) := by
    have dd := fun u => (dh p 1 r u).sub (((hasDerivAt_id' u).neg.exp).const_mul k)
    apply monotone_of_deriv_nonneg (fun u => (dd u).differentiableAt)
    intro u
    have hr : Y p r u ^ 2 + Z p r u ^ 2 < 16 := by
      unfold Y Z
      nlinarith [congrArg (fun a => (p 1 ^ 2 + p 2 ^ 2)*a) (sin_sq_add_cos_sq (u-r))]
    have ha : A p 1 r u ≤ 0 := by
      unfold A
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith [sq_nonneg (Z p r u)])
    have hw : W p 1 r u ^ 2 ≤ c^2 := by
      unfold W c
      rw [sub_eq_add_neg, exp_add, mul_pow, mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr ha))) (sq_nonneg _)
    have hb : 1 + ((Y p r u + Z p r u) * W p 1 r u)^2 ≤ k := by
      unfold k
      rw [mul_pow]
      gcongr
      nlinarith [sq_nonneg (Y p r u - Z p r u)]
    rw [(dd u).deriv]
    unfold D
    simp only [Pi.neg_apply]
    nlinarith [mul_le_mul_of_nonneg_left hb (exp_pos (-u)).le]
  refine ⟨_, tendsto_atTop_ciInf hanti ⟨H p 1 r 0 - k * exp (-0), ?_⟩⟩
  rintro _ ⟨u,rfl⟩
  rcases le_total u 0 with h|h
  · exact (sub_le_self _ (by positivity)).trans (hanti h)
  · exact (hm h).trans (sub_le_self _ (by positivity))

def region : Set E := {p | 0 < p 0 ∧ p 1 ^ 2 + p 2 ^ 2 < 16 ∧ 0 < B (p 1) (p 2)}

lemma positive : 0 < volume region := by
  have ho : IsOpen region := by
    unfold region B
    exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (show Continuous (fun p : E => p 1 ^ 2 + p 2 ^ 2) by fun_prop)
        continuous_const).inter (isOpen_lt continuous_const
          (show Continuous (fun p : E => p 1 - p 2 - 4) by fun_prop)))
  exact ho.measure_pos volume ⟨![1,3,-2,0,0], by
    change (0 : ℝ) < 1 ∧ (3 : ℝ)^2 + (-2 : ℝ)^2 < 16 ∧ 0 < B 3 (-2)
    norm_num [B]⟩

def angle (r : ℝ) (n : ℕ) := r + n * (2 * π)

lemma later (r : ℝ) : Tendsto (angle r) atTop atTop := by
  exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const
    (by positivity : 0 < 2 * π))

lemma turn (p : E) (r : ℝ) (n : ℕ) :
    Y p r (angle r n) = p 1 ∧ Z p r (angle r n) = p 2 := by
  have hc := cos_add_nat_mul_two_pi 0 n
  have hs := sin_add_nat_mul_two_pi 0 n
  simp only [zero_add, cos_zero, sin_zero] at hc hs
  simp [Y,Z,angle,hc,hs]

lemma wlim (p : E) (r : ℝ) (hp : p 1 ^ 2 + p 2 ^ 2 < 16) :
    Tendsto (fun n => W p 1 r (angle r n)) atTop (𝓝 0) := by
  have hy : 0 < 4 - p 1 := by nlinarith [sq_nonneg (p 2)]
  have ht := tendsto_atTop_add_const_left _ (A p 1 r r)
    ((Real.tendsto_exp_atTop.comp (later r)).atTop_mul_const hy)
  have hw := (tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (p 3)
  rw [mul_zero] at hw
  apply hw.congr'
  filter_upwards with n
  simp only [Function.comp_apply,W,A,one_mul,(turn p r n).1]
  ring_nf

lemma times (r : ℝ) : Tendsto (fun n => T 1 r (angle r n)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(later r).eventually (eventually_ge_atTop 0),
    (later r).eventually (eventually_ge_atTop (b/2 + sinh r))] with n hn hn'
  unfold T
  linarith [self_le_sinh_iff.mpr hn]

lemma back (r u : ℝ) : U 1 r (T 1 r u) = u := by
  unfold U T
  rw [show 1 * 2 * (sinh u - sinh r) / (1 * 2) + sinh r = sinh u by ring,
    arsinh_sinh]

end Spiral

open Spiral in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159109_c2.main) := by
  intro h
  have hz := h 5 F smooth complete ⟨V, vd, descent⟩
  apply positive.ne'
  refine measure_mono_null ?_ hz
  rintro p ⟨hx,hp,hb⟩
  let r := -log (p 0)
  obtain ⟨l,hl⟩ := hlim p r hp
  refine ⟨_, _, orbit p 1 r (by norm_num) (by simp [r,exp_log hx]),
    unstable (p 1) (p 2) l hb, _, times r, ?_⟩
  simp only [Function.comp_def, back]
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i <;> simp only [P, one_mul]
  · exact tendsto_exp_neg_atTop_nhds_zero.comp (later r)
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (turn p r n).1.symm)
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (turn p r n).2.symm)
  · exact wlim p r hp
  · exact hl.comp (later r)
