import OMAStatements.S_mo_160534_c2

open OMA.S_mo_160534_c2 Set

private lemma quad {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : r^2 ≤ a*b)
    (v u : ℝ) : 0 ≤ a*v^2 + 2*r*v*u + b*u^2 := by
  rcases ha.eq_or_lt with e | e
  · have : r = 0 := by rw [← e] at hr; nlinarith
    rw [this, ← e]
    simpa using mul_nonneg hb (sq_nonneg u)
  apply nonneg_of_mul_nonneg_right _ e
  nlinarith only [sq_nonneg (a*v + r*u), mul_le_mul_of_nonneg_right hr (sq_nonneg u)]

private noncomputable def flux (L p q : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  f x * (iteratedDeriv 3 f x + L x * deriv f x) -
  deriv f x * iteratedDeriv 2 f x - p x * deriv f x ^ 2 -
  q x * f x ^ 2 - 2*c*f x*deriv f x

private lemma estimate {h : ℝ} (hh : 0 < h) {L p q : ℝ → ℝ} {c m : ℝ}
    (hL : ContDiff ℝ 1 L) (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q)
    (H : ∀ x ∈ Icc (-h) h, ∀ v u : ℝ,
      0 ≤ (deriv p x + 2*c - p x ^ 2 - L x)*v^2 +
        2*(q x - c*p x)*v*u + (deriv q x - c^2 - m)*u^2)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (bc : clamped h f) :
    m * (∫ x in (-h)..h, f x ^ 2) ≤ ∫ x in (-h)..h, f x * op L f x := by
  have h₁ : ContDiff ℝ 3 (deriv f) := hf.deriv'
  have h₂ : ContDiff ℝ 2 (iteratedDeriv 2 f) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact h₁.deriv'
  have h₃ : ContDiff ℝ 1 (iteratedDeriv 3 f) := by
    rw [iteratedDeriv_succ]
    exact h₂.deriv'
  have hV : ContDiff ℝ 1 (deriv f) := h₁.of_le (by norm_num)
  have hU : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hW : ContDiff ℝ 1 (iteratedDeriv 2 f) := h₂.of_le (by norm_num)
  have hLV : ContDiff ℝ 1 (fun x => L x * deriv f x) := hL.mul hV
  let F := flux L p q c f
  have hF : ContDiff ℝ 1 F := by
    exact ((((hU.mul (h₃.add hLV)).sub (hV.mul hW)).sub
      (hp.mul (hV.pow 2))).sub (hq.mul (hU.pow 2))).sub
        ((contDiff_const.mul hU).mul hV)
  have hOp : Continuous (op L f) :=
    (hf.continuous_iteratedDeriv 4 (by norm_num)).add (hLV.continuous_deriv le_rfl)
  have iF := (hF.continuous_deriv le_rfl).intervalIntegrable (μ := MeasureTheory.volume) (-h) h
  have z : (∫ x in (-h)..h, deriv F x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hF.differentiable one_ne_zero x).hasDerivAt) iF]
    obtain ⟨a,b,d,e⟩ := bc
    simp [F, flux, a,b,d,e]
  have iM : IntervalIntegrable (fun x => m * f x ^ 2) MeasureTheory.volume (-h) h := (continuous_const (y := m) |>.mul (hf.continuous.pow 2)).intervalIntegrable (μ := MeasureTheory.volume) (-h) h
  have bound : (∫ x in (-h)..h, m * f x ^ 2 + deriv F x) ≤
      ∫ x in (-h)..h, f x * op L f x := by
    apply intervalIntegral.integral_mono_on (by linarith) (iM.add iF)
      ((hf.continuous.mul hOp).intervalIntegrable _ _)
    intro x hx
    have du := (hU.differentiable one_ne_zero x).hasDerivAt
    have dv : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hV.differentiable one_ne_zero x).hasDerivAt
    have dw : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
      rw [iteratedDeriv_succ (n := 2)]
      exact (hW.differentiable one_ne_zero x).hasDerivAt
    have dt : HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f x) x := by
      rw [iteratedDeriv_succ (n := 3)]
      exact (h₃.differentiable one_ne_zero x).hasDerivAt
    have dp := (hp.differentiable one_ne_zero x).hasDerivAt
    have dq := (hq.differentiable one_ne_zero x).hasDerivAt
    have df := ((((du.mul (dt.add (hLV.differentiable one_ne_zero x).hasDerivAt)).sub
      (dv.mul dw)).sub (dp.mul (dv.pow 2))).sub (dq.mul (du.pow 2))).sub
        ((du.const_mul (2*c)).mul dv)
    have dfF : HasDerivAt F _ x := df
    rw [dfF.deriv]
    norm_num [op, Pi.pow_apply, Pi.add_apply]
    nlinarith only [H x hx (deriv f x) (f x),
      sq_nonneg (iteratedDeriv 2 f x + p x * deriv f x + c * f x)]
  rw [intervalIntegral.integral_add iM iF, z, add_zero,
    intervalIntegral.integral_const_mul] at bound
  exact bound

private lemma spectral {h m : ℝ} {L : ℝ → ℝ} (hh : 0 < h)
    (H : ∀ f : ℝ → ℝ, ContDiff ℝ 4 f → clamped h f →
      m * (∫ x in (-h)..h, f x ^ 2) ≤ ∫ x in (-h)..h, f x * op L f x) :
    lowerBound h L m := by
  refine ⟨H, ?_⟩
  rintro μ ⟨f,hf,bc,⟨x,hx,nz⟩,eq⟩
  have pos : 0 < ∫ t in (-h)..h, f t ^ 2 :=
    intervalIntegral.integral_pos (by linarith) (hf.continuous.pow 2).continuousOn
      (fun t _ => sq_nonneg _) ⟨x,hx,sq_pos_of_ne_zero nz⟩
  apply le_of_mul_le_mul_right _ pos
  refine (H f hf bc).trans_eq ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by linarith : -h ≤ h)]
  intro t ht
  dsimp
  rw [eq t ht]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_160534_c2.main := by
  intro h hh L N E hL heven herr
  have hx' (x : ℝ) (hx : x ∈ Icc (-h) h) : |x| ∈ Icc (0 : ℝ) h :=
    ⟨abs_nonneg _, abs_le.mpr hx⟩
  have general : (∀ (p q : ℝ → ℝ) (c m : ℝ), ContDiff ℝ 1 p → ContDiff ℝ 1 q →
      (∀ x ∈ Set.Icc (-h) h,
        let A := deriv p x + 2*c - p x ^ 2 - (N |x| + E |x|)
        let B := deriv q x - c^2 - m
        0 ≤ A ∧ 0 ≤ B ∧ (q x - c*p x)^2 ≤ A*B) →
      lowerBound h L m) := by
    intro p q c m hp hq cert
    apply spectral hh
    apply estimate (c := c) (m := m) hh hL hp hq
    intro x hx v u
    have he : L |x| = L x := by
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, heven]
    have le := (abs_le.mp (herr |x| (hx' x hx))).2
    rw [he] at le
    obtain ⟨a,b,r⟩ := cert x hx
    have H := quad a b r v u
    nlinarith only [H, mul_le_mul_of_nonneg_right le (sq_nonneg v)]
  refine ⟨general, ?_, ?_⟩
  · intro c hc
    apply general (fun _ => 0) (fun _ => 0) c _ contDiff_const contDiff_const
    intro x hx
    have le := hc |x| (hx' x hx)
    simp only [deriv_const]
    refine ⟨by linarith, by linarith, ?_⟩
    exact le_of_eq (by ring)
  · intro d hd hdL
    let k := 1/(4*h^2)
    have hk : 0 < k := by unfold k; positivity
    have kd : d/(4*h^2) = d*k := by unfold k; ring
    rw [kd]
    apply general (fun x => 2*k*x) (fun x => 2*d*k*x) 0 _
      (contDiff_const.mul contDiff_id) (contDiff_const.mul contDiff_id)
    intro x hx
    have dx (a : ℝ) : deriv (fun t : ℝ => a*t) x = a := by
      simp
    simp only [dx, mul_zero, add_zero, zero_mul, sub_zero,
      zero_pow (by decide : 2 ≠ 0)]
    have hxx : x^2 ≤ h^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]
    have px : (2*k*x)^2 ≤ k := by
      calc
        _ = (2*k)^2*x^2 := mul_pow _ _ _
        _ ≤ (2*k)^2*h^2 := mul_le_mul_of_nonneg_left hxx (sq_nonneg _)
        _ = k := by unfold k; field_simp; norm_num
    have a : d ≤ 2*k - (2*k*x)^2 - (N |x| + E |x|) := by
      have le : N |x| + E |x| ≤ k - d := hdL |x| (hx' x hx)
      linarith
    have b : 2*d*k - d*k = d*k := by ring
    rw [b]
    refine ⟨hd.le.trans a, by positivity, ?_⟩
    calc
      _ = d^2 * (2*k*x)^2 := by ring
      _ ≤ d^2*k := mul_le_mul_of_nonneg_left px (sq_nonneg _)
      _ = d*(d*k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right a (by positivity)
