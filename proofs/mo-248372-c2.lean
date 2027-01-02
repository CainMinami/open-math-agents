import OMAStatements.S_mo_248372_c2
open OMA.S_mo_248372_c2 MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {n : ℕ}
def objective (G U : M n) : ℝ := Complex.normSq (Gᴴ * U).trace
def D (G U v : M n) : ℝ := 2 * (star (Gᴴ * U).trace * (Gᴴ * v).trace).re

lemma trD {f : ℝ → M n} {v : M n} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun x => (f x).trace) v.trace t := by
  exact (traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

lemma JD (G : M n) {f : ℝ → M n} {v : M n} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun x => objective G (f x)) (D G (f t) v) t := by
  have hz := trD (hf.const_mul Gᴴ)
  have hr : HasDerivAt (fun x => (Gᴴ * f x).trace.re) (Gᴴ * v).trace.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz
  have hi : HasDerivAt (fun x => (Gᴴ * f x).trace.im) (Gᴴ * v).trace.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz
  unfold objective D
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  convert (hr.fun_mul hr).add (hi.fun_mul hi) using 1
  all_goals first | rfl | ring

lemma LD (G U v : M n) (hu : U * Uᴴ = 1) (ht : vᴴ * U + Uᴴ * v = 0) :
    L G U v = D G U v := by
  have h1 : (vᴴ * G).trace = star (Gᴴ * v).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have h2 : (G * Uᴴ).trace = star (Gᴴ * U).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm]
  have he : (vᴴ * (U * Gᴴ * U)).trace = -(Gᴴ * v).trace := by
    rw [← mul_assoc, ← mul_assoc, eq_neg_of_add_eq_zero_left ht, neg_mul, neg_mul,
      trace_neg, mul_assoc Uᴴ, mul_assoc Uᴴ, trace_mul_comm Uᴴ, mul_assoc, hu, mul_one, trace_mul_comm]
  unfold L grad D
  rw [mul_sub, mul_smul_comm, mul_smul_comm, trace_sub, trace_smul, trace_smul, h1, h2, he]
  simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

lemma unit (U : M n) (h : U ∈ specialUnitaryGroup (Fin n) ℂ) :
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 :=
  (mem_specialUnitaryGroup_iff.mp h).1

lemma pathD (G : M n) {f : ℝ → M n} {v : M n} {t : ℝ}
    (hs : ∀ x, f x ∈ specialUnitaryGroup (Fin n) ℂ) (hf : HasDerivAt f v t) :
    HasDerivAt (fun x => objective G (f x)) (L G (f t) v) t := by
  have hc : (fun x => star (f x) * f x) = fun _ => 1 :=
    funext fun x => (unit _ (hs x)).1
  have hd := hf.star.fun_mul hf
  rw [hc] at hd
  rw [LD G _ _ (unit _ (hs t)).2 (hd.unique (hasDerivAt_const t (1 : M n)))]
  exact JD G hf

lemma velD (G U : M n) {f : ℝ → M n} {v : M n} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun x => L G U (f x)) (L G U v) t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (trD (hf.star.mul_const (grad G U)))

lemma velS (G U v : M n) (r : ℝ) : L G U (r • v) = r * L G U v := by
  simp [L, conjTranspose_smul, trace_smul, Complex.real_smul]

lemma contTr {f : ℝ → M n} (hf : Continuous f) : Continuous (fun x => (f x).trace) :=
  (traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.continuous.comp hf

lemma contL (G : M n) {f g : ℝ → M n} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => L G (f t) (g t)) := by
  have hs : Continuous (fun t => (f t)ᴴ) := hf.star
  have ht : Continuous (fun t => (g t)ᴴ) := hg.star
  exact Complex.continuous_re.comp (contTr (ht.mul (((contTr (continuous_const.mul hf)).smul continuous_const).sub
    ((contTr (continuous_const.mul hs)).smul ((hf.mul continuous_const).mul hf)))))

lemma boundary (G : M n) (a b : ℝ) {f : ℝ → M n}
    (hs : ∀ x, f x ∈ specialUnitaryGroup (Fin n) ℂ)
    (hf : ∀ t, DifferentiableAt ℝ f t) (hc : Continuous (deriv f)) :
    action G a b f = objective G (f b) - objective G (f a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => pathD G hs (hf t).hasDerivAt)
    ((contL G (Differentiable.continuous hf) hc).intervalIntegrable a b)

lemma transport (A B : M n) (r q : ℝ) (ha : su A) (hb : su B)
    {u v : ℝ → M n} {t : ℝ}
    (hu : HasDerivAt u ((A + r • B) * u t) t)
    (hv : HasDerivAt v ((A + r • B) * v t + q • (B * u t)) t) :
    HasDerivAt (fun x => (u x)ᴴ * v x) (q • ((u t)ᴴ * B * u t)) t := by
  have he : (A + r • B)ᴴ = -(A + r • B) := by
    simp [conjTranspose_smul, ha.1, hb.1, add_comm]
  have hd := hu.star.fun_mul hv
  simp only [star_eq_conjTranspose, conjTranspose_mul, he, mul_neg, neg_mul] at hd
  rw [mul_assoc, mul_add, mul_smul_comm, neg_add_cancel_left] at hd
  rw [mul_assoc]
  exact hd

theorem OMA.solution : type_of% @OMA.S_mo_248372_c2.main := by
  intro n G A B a b w U X V hab _hG ha hb _hgen hw hs hx hi he hd hv
  have us (t : ℝ) : U t ∈ specialUnitaryGroup (Fin n) ℂ := by
    rw [← hx 0]
    exact hs 0 0 t
  have ud (t : ℝ) : HasDerivAt U ((A + w t • B) * U t) t := by
    simpa only [hx, zero_mul, add_zero] using he 0 0 t
  have uc : Continuous U := continuous_iff_continuousAt.mpr fun t => (ud t).continuousAt
  have sc : Continuous (switching G B U b) := by
    have hstar : Continuous (fun t => (U t)ᴴ) := uc.star
    exact contL G continuous_const (continuous_const.mul ((hstar.mul continuous_const).mul uc))
  have endpt (h : C(ℝ, ℝ)) (s : ℝ) :
      action G a b (X h s) = objective G (X h s b) - objective G (U a) := by
    have hc : Continuous (X h s) :=
      continuous_iff_continuousAt.mpr fun t => (he h s t).continuousAt
    rw [boundary G a b (hs h s) (fun t => (he h s t).differentiableAt), hi]
    rw [show deriv (X h s) = fun t => (A + (w t + s * h t) • B) * X h s t from
      funext fun t => (he h s t).deriv]
    exact (continuous_const.add ((hw.add (continuous_const.mul h.continuous)).smul
      continuous_const)).mul hc
  have variation (h : C(ℝ, ℝ)) :
      HasDerivAt (fun s => action G a b (X h s))
        (∫ t in a..b, h t * switching G B U b t) 0 := by
    have va : V h a = 0 := by
      have d := hd h a
      simp only [hi] at d
      exact d.unique (hasDerivAt_const 0 (U a))
    have eq : (∫ t in a..b, h t * switching G B U b t) = L G (U b) (V h b) := by
      let F := fun t => L G (U b) (U b * ((U t)ᴴ * V h t))
      have df (t : ℝ) : HasDerivAt F (h t * switching G B U b t) t := by
        have d := velD G (U b)
          ((transport A B (w t) (h t) ha hb (ud t) (hv h t)).const_mul (U b))
        rw [mul_smul_comm, velS] at d
        exact d
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => df t)
        ((h.continuous.mul sc).intervalIntegrable a b)]
      simp only [F, va, mul_zero, ← mul_assoc, (unit _ (us b)).2, one_mul]
      simp [L]
    simp only [endpt, eq]
    have d := (pathD G (f := fun s => X h s b) (fun s => hs h s b) (hd h b)).sub_const
      (objective G (U a))
    rw [hx] at d
    exact d
  constructor
  · intro stat t ht
    let k : C(ℝ, ℝ) := ⟨_, sc⟩
    have hz := (variation k).unique (stat k)
    by_contra hn
    exact (intervalIntegral.integral_pos hab (k.continuous.mul sc).continuousOn
      (fun x _ => mul_self_nonneg _) ⟨t, ht, mul_self_pos.mpr hn⟩).ne hz.symm
  · intro zero h
    have eq : (∫ t in a..b, h t * switching G B U b t) = ∫ _ in a..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hab.le]
      intro t ht
      simp [zero t ht]
    simpa only [eq, intervalIntegral.integral_zero] using variation h
