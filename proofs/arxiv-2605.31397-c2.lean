import OMAStatements.S_arxiv_2605_31397_c2
import Mathlib

open OMA.S_arxiv_2605_31397_c2 Real MeasureTheory

namespace BubB

lemma cd1 {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) :
    ContDiffOn ℝ 1 f s ↔ DifferentiableOn ℝ f s ∧ ContinuousOn (deriv f) s := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
  simp

/-- `w = (r² - C² - 1)/2`. -/
noncomputable def w (C r : ℝ) : ℝ := (r ^ 2 - C ^ 2 - 1) / 2
noncomputable def S (C r : ℝ) : ℝ := √((w C r) ^ 2 - C ^ 2)
noncomputable def q (C r : ℝ) : ℝ := r * (1 + w C r) / (2 * S C r)

lemma w_gt {C r : ℝ} (hC : 0 < C) (hr : C + 1 < r) : C < w C r := by
  unfold w; nlinarith

lemma S_pos {C r : ℝ} (hC : 0 < C) (hr : C + 1 < r) : 0 < S C r := by
  have := w_gt hC hr
  unfold S; apply sqrt_pos.mpr; nlinarith

lemma S_sq {C r : ℝ} (hC : 0 < C) (hr : C + 1 < r) : S C r ^ 2 = (w C r) ^ 2 - C ^ 2 := by
  have := w_gt hC hr
  unfold S; apply sq_sqrt; nlinarith

lemma w_deriv (C r : ℝ) : HasDerivAt (w C) r r := by
  have h := (((hasDerivAt_pow 2 r).sub_const (C ^ 2)).sub_const 1).div_const 2
  refine h.congr_deriv ?_
  norm_num

lemma bubble_eq (C r : ℝ) : bubble C r = (arcosh (w C r / C) + S C r) / 2 := by
  unfold bubble S w
  rw [div_div]

lemma bubble_deriv {C r : ℝ} (hC : 0 < C) (hr : C + 1 < r) : HasDerivAt (bubble C) (q C r) r := by
  have hw := w_gt hC hr
  have hS := S_pos hC hr
  have h1 : (1:ℝ) < w C r / C := by rw [lt_div_iff₀ hC]; linarith
  have h2 := (hasDerivAt_arcosh h1).comp r ((w_deriv C r).div_const C)
  have h3 : HasDerivAt (S C) ((2 * w C r * r) / (2 * S C r)) r := by
    have h := (((w_deriv C r).pow 2).sub_const (C ^ 2)).sqrt
      (by simp only [Pi.pow_apply]; nlinarith)
    refine h.congr_deriv ?_
    unfold S; simp
  have h4 := (h2.add h3).div_const 2
  have e : √((w C r / C) ^ 2 - 1) = S C r / C := by
    rw [show (w C r / C) ^ 2 - 1 = (S C r / C) ^ 2 by rw [div_pow, div_pow, S_sq hC hr]; field_simp]
    exact sqrt_sq (by positivity)
  have h5 : HasDerivAt (fun r => (arcosh (w C r / C) + S C r) / 2) (q C r) r := by
    refine h4.congr_deriv ?_
    rw [e]; unfold q; field_simp
  exact h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => bubble_eq C x)

lemma q_gt {C r : ℝ} (hC : 0 < C) (hr : C + 1 < r) : r / 2 < q C r := by
  have hw := w_gt hC hr
  have hS := S_pos hC hr
  have h1 : S C r < 1 + w C r := by
    have := S_sq hC hr
    nlinarith
  unfold q
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left h1 (show 0 < r by linarith)]

lemma q_root {C r : ℝ} (hC : 0 < C) (hr : C + 1 < r) :
    √((q C r) ^ 2 - r ^ 2 / 4) = r ^ 2 / (2 * S C r) := by
  have hS := S_pos hC hr
  rw [show (q C r) ^ 2 - r ^ 2 / 4 = (r ^ 2 / (2 * S C r)) ^ 2 by
    have h := S_sq hC hr
    have h2 : 2 * w C r = r ^ 2 - C ^ 2 - 1 := by unfold w; ring
    have h3 : (1 + w C r) ^ 2 = r ^ 2 + S C r ^ 2 := by rw [h]; linear_combination h2
    unfold q
    rw [div_pow, mul_pow, h3]
    field_simp
    ring]
  exact sqrt_sq (by positivity)

/-- pointwise concavity, with the equality case -/
lemma point {C r p : ℝ} (hC : 0 < C) (hr : C + 1 < r) (hp : r / 2 ≤ p) :
    √(p ^ 2 - r ^ 2 / 4) * r ≤ √((q C r) ^ 2 - r ^ 2 / 4) * r + (1 + w C r) * (p - q C r) ∧
    (√(p ^ 2 - r ^ 2 / 4) * r = √((q C r) ^ 2 - r ^ 2 / 4) * r + (1 + w C r) * (p - q C r) →
      p = q C r) := by
  have hr0 : 0 < r := by linarith
  have hw := w_gt hC hr
  have hS := S_pos hC hr
  have hq := q_gt hC hr
  set A := √((q C r) ^ 2 - r ^ 2 / 4) with hA
  set B := √(p ^ 2 - r ^ 2 / 4) with hB
  have hA0 : 0 < A := by rw [hA]; apply sqrt_pos.mpr; nlinarith
  have hB0 : 0 ≤ B := sqrt_nonneg _
  have hA2 : A ^ 2 = (q C r) ^ 2 - r ^ 2 / 4 := by rw [hA]; apply sq_sqrt; nlinarith
  have hB2 : B ^ 2 = p ^ 2 - r ^ 2 / 4 := by rw [hB]; apply sq_sqrt; nlinarith
  have hrel : A * (1 + w C r) = r * q C r := by
    rw [hA, q_root hC hr]; unfold q; field_simp
  -- multiply by A
  have key : (A * r + (1 + w C r) * (p - q C r)) * A = r * (p * q C r - r ^ 2 / 4) := by
    linear_combination r * hA2 + (p - q C r) * hrel
  have hpq : 0 ≤ p * q C r - r ^ 2 / 4 := by nlinarith
  have hCS : (A * B) ^ 2 + r ^ 2 / 4 * (p - q C r) ^ 2 = (p * q C r - r ^ 2 / 4) ^ 2 := by
    rw [mul_pow, hA2, hB2]; ring
  have hle : A * B ≤ p * q C r - r ^ 2 / 4 := by
    apply le_of_sq_le_sq _ hpq
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (p - q C r))]
  constructor
  · apply le_of_mul_le_mul_right _ hA0
    rw [key]; nlinarith
  · intro h
    have h1 : A * B = p * q C r - r ^ 2 / 4 := by
      have h2 : B * r * A = r * (p * q C r - r ^ 2 / 4) := by rw [h, key]
      apply mul_left_cancel₀ hr0.ne'; linarith
    rw [h1] at hCS
    have h3 : r ^ 2 / 4 * (p - q C r) ^ 2 = 0 := by linarith
    have h4 : (p - q C r) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h3 with h5 | h5
      · exact absurd h5 (by positivity)
      · exact h5
    have := pow_eq_zero_iff (two_ne_zero) |>.mp h4
    linarith

lemma w_cont (C : ℝ) : Continuous (w C) := by unfold w; fun_prop
lemma S_cont (C : ℝ) : Continuous (S C) := by unfold S; have := w_cont C; fun_prop

lemma q_cont {C : ℝ} (hC : 0 < C) : ContinuousOn (q C) (Set.Ioi (C + 1)) := by
  have h1 := w_cont C
  have h2 := S_cont C
  unfold q
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro r hr
  have := S_pos hC hr
  positivity

lemma bubble_comp {C a b : ℝ} (hC : 0 < C) (ha : C + 1 < a) :
    Competitor C a b (bubble C) := by
  refine ⟨⟨Set.Ioi (C + 1), isOpen_Ioi, fun r hr => lt_of_lt_of_le ha hr.1, ?_⟩, rfl, rfl, ?_, rfl⟩
  · rw [cd1 isOpen_Ioi]
    refine ⟨fun r hr => (bubble_deriv hC hr).differentiableAt.differentiableWithinAt, ?_⟩
    exact (q_cont hC).congr fun r hr => (bubble_deriv hC hr).deriv
  · intro r hr
    have hr' : C + 1 < r := lt_of_lt_of_le ha hr.1
    rw [(bubble_deriv hC hr').deriv]
    exact (q_gt hC hr').le

lemma max_area {C a b : ℝ} (hC : 0 < C) (ha : C + 1 < a) (hab : a < b) {g : ℝ → ℝ}
    (hg : Competitor C a b g) : area a b g ≤ area a b (bubble C) ∧
        (area a b g = area a b (bubble C) ↔ ∀ r ∈ Set.Icc a b, g r = bubble C r) := by
  obtain ⟨⟨U, hU, hUI, hgU⟩, hga, hgb, hgs, hvol⟩ := hg
  rw [cd1 hU] at hgU
  have hI : ∀ r ∈ Set.Icc a b, C + 1 < r := fun r hr => lt_of_lt_of_le ha hr.1
  have hgd : ∀ r ∈ Set.Icc a b, HasDerivAt g (deriv g r) r := fun r hr =>
    ((hgU.1 r (hUI hr)).differentiableAt (hU.mem_nhds (hUI hr))).hasDerivAt
  have hbd : ∀ r ∈ Set.Icc a b, HasDerivAt (bubble C) (q C r) r := fun r hr =>
    bubble_deriv hC (hI r hr)
  have cg' : ContinuousOn (deriv g) (Set.Icc a b) := hgU.2.mono hUI
  have cq : ContinuousOn (q C) (Set.Icc a b) := (q_cont hC).mono hI
  have cg : ContinuousOn g (Set.Icc a b) := fun r hr => (hgd r hr).continuousAt.continuousWithinAt
  have cb : ContinuousOn (bubble C) (Set.Icc a b) :=
    fun r hr => (hbd r hr).continuousAt.continuousWithinAt
  have cw := w_cont C
  have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc a b) → IntervalIntegrable f volume a b :=
    fun h => (hu ▸ h : ContinuousOn _ (Set.uIcc a b)).intervalIntegrable
  -- integration by parts
  have hparts : ∫ r in a..b, (1 + w C r) * (deriv g r - q C r) = 0 := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
      (u := fun r => 1 + w C r) (u' := fun r => r) (v := fun r => g r - bubble C r)
      (v' := fun r => deriv g r - q C r)
      (fun r _ => by simpa using (w_deriv C r).const_add 1)
      (fun r hr => (hgd r (hu ▸ hr)).sub (hbd r (hu ▸ hr)))
      (ii (by fun_prop)) (ii (cg'.sub cq))
    rw [h]
    simp only [hga, hgb, sub_self, mul_zero, zero_sub, neg_eq_zero]
    have : ∀ r, r * (g r - bubble C r) = g r * r - bubble C r * r := fun r => by ring
    simp only [this]
    have i1 : IntervalIntegrable (fun r => g r * r) volume a b := ii (by fun_prop)
    have i2 : IntervalIntegrable (fun r => bubble C r * r) volume a b := ii (by fun_prop)
    rw [intervalIntegral.integral_sub i1 i2]
    linarith
  set D : ℝ → ℝ := fun r => (√((q C r) ^ 2 - r ^ 2 / 4) * r + (1 + w C r) * (deriv g r - q C r)) -
    √((deriv g r) ^ 2 - r ^ 2 / 4) * r with hD
  have c1 : ContinuousOn (fun r => √((q C r) ^ 2 - r ^ 2 / 4) * r) (Set.Icc a b) := by fun_prop
  have c2 : ContinuousOn (fun r => √((deriv g r) ^ 2 - r ^ 2 / 4) * r) (Set.Icc a b) := by fun_prop
  have c3 : ContinuousOn (fun r => (1 + w C r) * (deriv g r - q C r)) (Set.Icc a b) := by fun_prop
  have cD : ContinuousOn D (Set.Icc a b) := (c1.add c3).sub c2
  have hDn : ∀ r ∈ Set.Icc a b, 0 ≤ D r := fun r hr =>
    sub_nonneg.mpr (point hC (hI r hr) (hgs r hr)).1
  have hab' : area a b (bubble C) = ∫ r in a..b, √((q C r) ^ 2 - r ^ 2 / 4) * r := by
    unfold area
    apply intervalIntegral.integral_congr
    intro r hr
    simp only [(hbd r (hu ▸ hr)).deriv]
  have hDi : ∫ r in a..b, D r = area a b (bubble C) - area a b g := by
    rw [hD, intervalIntegral.integral_sub ((ii c1).add (ii c3)) (ii c2),
      intervalIntegral.integral_add (ii c1) (ii c3), hparts, add_zero, hab']
    rfl
  constructor
  · have := intervalIntegral.integral_nonneg (μ := volume) hab.le hDn
    linarith
  · constructor
    · intro he
      have h0 : ∫ r in a..b, D r = 0 := by rw [hDi, he, sub_self]
      have hD0 : ∀ r ∈ Set.Icc a b, D r = 0 := by
        by_contra hcon
        push Not at hcon
        obtain ⟨c, hc, hc0⟩ := hcon
        have := intervalIntegral.integral_pos hab cD
          (fun r hr => hDn r (Set.Ioc_subset_Icc_self hr)) ⟨c, hc, lt_of_le_of_ne (hDn c hc) hc0.symm⟩
        linarith
      have hpq : ∀ r ∈ Set.Icc a b, deriv g r = q C r := fun r hr =>
        (point hC (hI r hr) (hgs r hr)).2 (by have := hD0 r hr; simp only [hD] at this; linarith)
      intro r hr
      have hcst := constant_of_has_deriv_right_zero (f := fun r => g r - bubble C r) (a := a) (b := b)
        (cg.sub cb) (fun x hx => by
          have hx' := Set.Ico_subset_Icc_self hx
          have := (hgd x hx').sub (hbd x hx')
          rw [hpq x hx', sub_self] at this
          exact this.hasDerivWithinAt) r hr
      simp only [hga, sub_self] at hcst
      linarith
    · intro he
      -- equal functions on [a,b] have equal derivatives inside
      have : ∀ r ∈ Set.Ioo a b, deriv g r = deriv (bubble C) r := fun r hr =>
        Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2)
          fun x hx => he x (Set.Ioo_subset_Icc_self hx))
      unfold area
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      simp only [this r hr]

lemma fields (g : ℝ → ℝ) (x y z : ℝ) (hxy : |y| < x) (hg : DifferentiableAt ℝ g √(x ^ 2 - y ^ 2)) :
      let F : ℝ × ℝ × ℝ → ℝ := fun p => p.2.2 - g √(p.1 ^ 2 - p.2.1 ^ 2)
      (X F (x, y, z)) ^ 2 - (Y F (x, y, z)) ^ 2 =
        (deriv g √(x ^ 2 - y ^ 2)) ^ 2 - (√(x ^ 2 - y ^ 2)) ^ 2 / 4 := by
  intro F
  have hpos : 0 < x ^ 2 - y ^ 2 := by
    have := abs_nonneg y
    have h := sq_abs y
    nlinarith
  set r := √(x ^ 2 - y ^ 2) with hr
  have hr0 : 0 < r := sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = x ^ 2 - y ^ 2 := sq_sqrt hpos.le
  have hX : X F (x, y, z) = -y / 2 - deriv g r * (x / r) := by
    unfold X
    apply HasDerivAt.deriv
    have e : (fun t => F (mul (x, y, z) (t, 0, 0))) =
        fun t => (z + -y / 2 * t) - g √((x + t) ^ 2 - y ^ 2) := by
      funext t; simp only [F, mul, add_zero, mul_zero, zero_sub]; ring_nf
    rw [e]
    have h1 : HasDerivAt (fun t : ℝ => z + -y / 2 * t) (-y / 2) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul (-y / 2)).const_add z
    have h2 : HasDerivAt (fun t : ℝ => (x + t) ^ 2 - y ^ 2) (2 * x) 0 := by
      have := (((hasDerivAt_id (0:ℝ)).const_add x).pow 2).sub_const (y ^ 2)
      simpa using this
    have h3 : HasDerivAt (fun t : ℝ => √((x + t) ^ 2 - y ^ 2)) (x / r) 0 := by
      have := h2.sqrt (by simpa using hpos.ne')
      convert this using 1
      simp only [add_zero, ← hr]; field_simp
    have h4 : HasDerivAt g (deriv g r) (√((x + 0) ^ 2 - y ^ 2)) := by
      rw [add_zero, ← hr]; exact hg.hasDerivAt
    exact h1.sub (h4.comp (0:ℝ) h3)
  have hY : Y F (x, y, z) = x / 2 - deriv g r * (-y / r) := by
    unfold Y
    apply HasDerivAt.deriv
    have e : (fun t => F (mul (x, y, z) (0, t, 0))) =
        fun t => (z + x / 2 * t) - g √(x ^ 2 - (y + t) ^ 2) := by
      funext t; simp only [F, mul, add_zero, zero_mul, sub_zero]; ring_nf
    rw [e]
    have h1 : HasDerivAt (fun t : ℝ => z + x / 2 * t) (x / 2) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul (x / 2)).const_add z
    have h2 : HasDerivAt (fun t : ℝ => x ^ 2 - (y + t) ^ 2) (-(2 * y)) 0 := by
      have := (((hasDerivAt_id (0:ℝ)).const_add y).pow 2).const_sub (x ^ 2)
      simpa using this
    have h3 : HasDerivAt (fun t : ℝ => √(x ^ 2 - (y + t) ^ 2)) (-y / r) 0 := by
      have := h2.sqrt (by simpa using hpos.ne')
      convert this using 1
      simp only [add_zero, ← hr]; field_simp
    have h4 : HasDerivAt g (deriv g r) (√(x ^ 2 - (y + 0) ^ 2)) := by
      rw [add_zero, ← hr]; exact hg.hasDerivAt
    exact h1.sub (h4.comp (0:ℝ) h3)
  rw [hX, hY]
  have hd : (deriv g r) ^ 2 = (deriv g r) ^ 2 * ((x ^ 2 - y ^ 2) / r ^ 2) := by
    rw [← hr2, div_self (by positivity), mul_one]
  rw [hr2]
  rw [hd]
  field_simp
  ring

lemma param (C s v : ℝ) (hC : 0 < C) (hs : 0 ≤ s) :
      bubble C √((cosh (s + v) + C * cosh v) ^ 2 - (sinh (s + v) + C * sinh v) ^ 2) =
        (s + C * sinh s) / 2 := by
  have h1 : (cosh (s + v) + C * cosh v) ^ 2 - (sinh (s + v) + C * sinh v) ^ 2 =
      1 + C ^ 2 + 2 * C * cosh s := by
    have e1 := cosh_sq_sub_sinh_sq (s + v)
    have e2 := cosh_sq_sub_sinh_sq v
    have e3 : cosh s = cosh (s + v) * cosh v - sinh (s + v) * sinh v := by
      rw [← cosh_sub]; ring_nf
    rw [e3]; linear_combination e1 + C ^ 2 * e2
  have hp : 0 ≤ 1 + C ^ 2 + 2 * C * cosh s := by have := cosh_pos s; positivity
  have h2 : (√((cosh (s + v) + C * cosh v) ^ 2 - (sinh (s + v) + C * sinh v) ^ 2)) ^ 2 =
      1 + C ^ 2 + 2 * C * cosh s := by rw [h1, sq_sqrt hp]
  unfold bubble
  rw [h2]
  have h3 : (1 + C ^ 2 + 2 * C * cosh s - C ^ 2 - 1) / (2 * C) = cosh s := by field_simp; ring
  have h4 : ((1 + C ^ 2 + 2 * C * cosh s - C ^ 2 - 1) / 2) ^ 2 - C ^ 2 = (C * sinh s) ^ 2 := by
    have := cosh_sq_sub_sinh_sq s
    linear_combination C ^ 2 * this
  rw [h3, h4, arcosh_cosh hs, sqrt_sq (mul_nonneg hC.le (sinh_nonneg_iff.mpr hs))]

end BubB

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_31397_c2.main :=
  ⟨fun _ _ _ hC ha hab => ⟨BubB.bubble_comp hC ha, fun _ hg => BubB.max_area hC ha hab hg⟩,
    fun g x y z h1 h2 => BubB.fields g x y z h1 h2, fun C s v h1 h2 => BubB.param C s v h1 h2⟩
