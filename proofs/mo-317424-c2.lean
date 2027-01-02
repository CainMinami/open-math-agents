import OMAStatements.S_mo_317424_c2

open OMA.S_mo_317424_c2 Set Filter Topology
noncomputable section
namespace TorusNLS

def datum (x : ℝ) : ℂ := Real.sin x

theorem sine_mem : Hs 5 datum := by
  let b : ℕ → ℂ := fun n => if n = 1 then 1 else 0
  let a : ℕ → ℂ := fun _ => 0
  refine ⟨(∑' n, weight 5 a b n) + 1, a, b, by simp [b], ?_, by linarith, ?_⟩
  · apply summable_of_ne_finset_zero (s := {1})
    intro n hn
    simp [weight, a, b, show n ≠ 1 by simpa using hn]
  · intro x
    simpa [a, b, datum] using (hasSum_single 1 (f := fun n : ℕ =>
      a n * (Real.cos (n * x) : ℂ) + b n * (Real.sin (n * x) : ℂ))
      (by intro n hn; simp [a, b, hn]))

variable {T s R : ℝ} {u v w : ℝ → ℝ → ℂ}

theorem flip_small {f : ℝ → ℂ} (h : Small s R f) :
    Small s R (fun x => -f (-x)) := by
  obtain ⟨a, b, hb, hs, hr, hx⟩ := h
  have he : weight s (-a) b = weight s a b := by
    funext n
    simp [weight]
  refine ⟨-a, b, hb, he.symm ▸ hs, ?_, ?_⟩
  · rw [he]; exact hr
  · intro x
    convert! (hx (-x)).neg using 1
    funext n
    simp [Real.cos_neg, Real.sin_neg]
    ring

def flipSpace (u : ℝ → ℝ → ℂ) (t x : ℝ) := -u t (-x)

theorem flip_path (h : OMA.S_mo_317424_c2.Path s T u) :
    OMA.S_mo_317424_c2.Path s T (flipSpace u) := by
  intro t ht
  obtain ⟨⟨B, hb⟩, hc⟩ := h t ht
  refine ⟨⟨B, flip_small hb⟩, ?_⟩
  intro ε hε
  obtain ⟨δ, hd, hh⟩ := hc ε hε
  refine ⟨δ, hd, fun r hr hrt => ?_⟩
  simpa only [flipSpace, neg_sub, neg_sub_neg] using flip_small (hh r hr hrt)

theorem flip_joint (h : Joint T u) : Joint T (flipSpace u) := by
  intro t ht x
  exact ((h t ht (-x)).comp (x := (t,x))
    (show ContinuousAt (fun p : ℝ × ℝ => (p.1,-p.2)) (t,x) by fun_prop)).neg

theorem flip_deriv {f : ℝ → ℂ} {d : ℂ} {x : ℝ} (h : HasDerivAt f d (-x)) :
    HasDerivAt (fun y => f (-y)) (-d) x := by
  simpa using (HasDerivAt.comp_const_sub (f := f) 0 x (by simpa using h) (f' := d))

theorem flip_twice (h : Twice T u v) : Twice T (flipSpace u) (flipSpace v) := by
  obtain ⟨a, hu, ha, hv, hd⟩ := h
  refine ⟨fun t x => a t (-x), flip_joint hu, ?_, flip_joint hv, ?_⟩
  · intro t ht x
    exact (ha t ht (-x)).comp (x := (t,x))
      (show ContinuousAt (fun p : ℝ × ℝ => (p.1,-p.2)) (t,x) by fun_prop)
  · intro t ht x
    obtain ⟨h₁, h₂⟩ := hd t ht (-x)
    exact ⟨by simpa only [neg_neg] using! (flip_deriv h₁).neg, flip_deriv h₂⟩

theorem twice_unique (h : Twice T u v) {U V : ℝ → ℝ → ℂ} (H : Twice T U V)
    {t : ℝ} (ht : t ∈ Ioo (-T) T) (e : u t = U t) : v t = V t := by
  obtain ⟨a, -, -, -, ha⟩ := h
  obtain ⟨b, -, -, -, hb⟩ := H
  have he : a t = b t := by
    funext x
    exact (ha t ht x).1.unique (e.symm ▸ (hb t ht x).1)
  funext x
  exact (ha t ht x).2.unique (he.symm ▸ (hb t ht x).2)

def Evol (T : ℝ) (u v : ℝ → ℝ → ℂ) :=
  ∀ t ∈ Ioo (-T) T, ∀ x, HasDerivAt (fun r => u r x)
    (Complex.I * (v t x + N (u t x))) t

theorem flip_evol (h : Evol T u v) : Evol T (flipSpace u) (flipSpace v) := by
  intro t ht x
  have H := (h t ht (-x)).neg
  change HasDerivAt (fun r => -u r (-x)) _ t
  convert! H using 1
  simp [flipSpace, N]
  ring

theorem vanish {f : ℝ → ℝ → ℂ} {t : ℝ} (h : flipSpace f t = f t) :
    f t 0 = 0 := by
  have hh : -f t 0 = f t 0 := by simpa [flipSpace] using congrFun h 0
  linear_combination (norm := ring) -hh / 2

theorem zero_small (f : ℝ → ℂ) (hr : 0 < R) : Small s R (fun x => f x - f x) := by
  refine ⟨0, 0, rfl, ?_, ?_, ?_⟩
  · rw [show weight s 0 0 = fun _ => 0 by funext n; simp [weight]]
    exact summable_zero
  · simpa [weight] using hr
  · intro x; simp

theorem extract_solution (h : LocalWP 5 1) :
    ∃ T : ℝ, 0 < T ∧ ∃ u v w : ℝ → ℝ → ℂ,
      u 0 = datum ∧ Twice T u v ∧ Twice T v w ∧ Evol T u v ∧
      ∀ t ∈ Ioo (-T) T, u t 0 = 0 ∧ v t 0 = 0 ∧ w t 0 = 0 := by
  obtain ⟨T, ρ, ht, hr, S, hs⟩ := h datum sine_mem
  obtain ⟨⟨hi, hp, he⟩, uniq, -⟩ := hs datum sine_mem (zero_small datum hr)
  simp only [Equation, if_pos (show (9:ℝ)/2 < 5 by norm_num), Complex.ofReal_one, one_mul] at he
  obtain ⟨v, w, hu, hv, hd⟩ := he
  have hevol : Evol T (S datum) v := hd
  have hf : Solves 5 1 T datum (flipSpace (S datum)) := by
    refine ⟨?_, flip_path hp, ?_⟩
    · funext x; simp [flipSpace, hi, datum]
    · simp only [Equation, if_pos (show (9:ℝ)/2 < 5 by norm_num), Complex.ofReal_one, one_mul]
      exact ⟨flipSpace v, flipSpace w, flip_twice hu, flip_twice hv, flip_evol hevol⟩
  refine ⟨T, ht, S datum, v, w, hi, hu, hv, hevol, ?_⟩
  intro t htime
  have e := uniq _ hf t htime
  have e' := twice_unique (flip_twice hu) hu htime e
  exact ⟨vanish e, vanish e', vanish (twice_unique (flip_twice hv) hv htime e')⟩

/- Two applications of the mean value inequality control the quadratic error,
uniformly also when time varies near a fixed time. -/
theorem quadratic_bound (f a b : ℝ → ℂ) (h : ℝ) {ε : ℝ} (he : 0 < ε)
    (hd : ∀ x, HasDerivAt f (a x) x ∧ HasDerivAt a (b x) x)
    (hb : ∀ x, |x| ≤ |h| → ‖b x‖ ≤ ε) :
    ‖f h - f 0 - (h : ℂ) * a 0‖ ≤ ε * |h| * |h| := by
  let J := Icc (-|h|) |h|
  have cv : Convex ℝ J := convex_Icc _ _
  have h0 : 0 ∈ J := ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  have h1 : h ∈ J := abs_le.mp le_rfl
  have ha : ∀ x ∈ J, ‖a x - a 0‖ ≤ ε * |h| := by
    intro x hx
    have H := cv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := a) (f' := b) (fun y _ => (hd y).2.hasDerivWithinAt)
      (fun y hy => hb y (abs_le.mpr hy)) h0 hx
    rw [sub_zero, Real.norm_eq_abs] at H
    exact H.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) he.le)
  have H := cv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => f x - (x : ℂ) * a 0) (f' := fun x => a x - a 0)
    (fun x _ => by
      have hx := (hd x).1.sub ((hasDerivAt_id' x).ofReal_comp.mul_const (a 0))
      simpa using! hx.hasDerivWithinAt (s := J)) ha h0 h1
  rw [sub_right_comm]
  simpa using H

def err (u a : ℝ → ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (u p.1 p.2 - u p.1 0 - (p.2 : ℂ) * a p.1 0) / (p.2 : ℂ)^2

theorem err_cont {a : ℝ → ℝ → ℂ} {t : ℝ} (ht : t ∈ Ioo (-T) T)
    (hv : Joint T v) (hz : v t 0 = 0)
    (hd : ∀ r ∈ Ioo (-T) T, ∀ x, HasDerivAt (u r) (a r x) x ∧
      HasDerivAt (a r) (v r x) x) : ContinuousAt (err u a) (t,0) := by
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨δ, hδ, hh⟩ := Metric.continuousAt_iff.mp (hv t ht 0) (ε/2) (half_pos he)
  refine ⟨min δ (min (t + T) (T - t)), lt_min hδ (lt_min (by linarith [ht.1])
    (by linarith [ht.2])), ?_⟩
  rintro ⟨r, h⟩ hdist
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, lt_min_iff] at hdist
  have hr : r ∈ Ioo (-T) T := by
    have hl := (abs_lt.mp hdist.2.1.1).1
    have hu := (abs_lt.mp hdist.2.2.1).2
    exact ⟨by linarith, by linarith⟩
  have hb : ∀ x, |x| ≤ |h| → ‖v r x‖ ≤ ε/2 := by
    intro x hx
    have H := hh (x := (r,x)) (by
      simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] using
        And.intro hdist.1.1 (lt_of_le_of_lt hx hdist.1.2))
    simpa [hz] using H.le
  rw [show err u a (t,0) = 0 by simp [err], dist_zero_right]
  by_cases h0 : h = 0
  · simpa [h0, err] using he
  change ‖(u r h - u r 0 - (h : ℂ) * a r 0) / (h : ℂ)^2‖ < ε
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_lt_iff₀ (by positivity)]
  apply lt_of_le_of_lt (quadratic_bound _ _ _ h (half_pos he) (hd r hr) hb)
  rw [mul_assoc, ← sq]
  exact mul_lt_mul_of_pos_right (half_lt_self he) (by positivity)

/- The second difference divided by h². For a smooth odd function it goes to
zero. For the nonlinearity we approach from h > 0, so that N(hz) = h² N(z). -/
def diffQ (u : ℝ → ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (u p.1 (2*p.2) - 2 * u p.1 p.2) / (p.2 : ℂ)^2

def twiceStep (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 2*p.2)

theorem scale_cont {f : ℝ × ℝ → ℂ} {t : ℝ} (h : ContinuousAt f (t,0)) :
    ContinuousAt (fun p => f (twiceStep p)) (t,0) := by
  have e : ContinuousAt f (twiceStep (t,0)) := by simpa [twiceStep] using h
  exact e.comp (show ContinuousAt twiceStep (t,0) by unfold twiceStep; fun_prop)

theorem diffQ_cont {t : ℝ} (ht : t ∈ Ioo (-T) T) (h : Twice T u v)
    (hu : ∀ r ∈ Ioo (-T) T, u r 0 = 0) (hv : v t 0 = 0) :
    ContinuousAt (diffQ u) (t,0) := by
  obtain ⟨a, -, -, hj, hd⟩ := h
  have hc := err_cont ht hj hv hd
  have H : ContinuousAt (fun p => 4 * err u a (twiceStep p) - 2 * err u a p) (t,0) :=
    (continuousAt_const.mul (scale_cont hc)).sub (continuousAt_const.mul hc)
  apply H.congr_of_eventuallyEq
  have hr : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, (0:ℝ)), p.1 ∈ Ioo (-T) T :=
    continuousAt_fst.eventually (Ioo_mem_nhds ht.1 ht.2)
  filter_upwards [hr] with p hp
  by_cases h0 : p.2 = 0
  · simp [diffQ, err, twiceStep, h0]
  simp only [err, twiceStep, diffQ, hu p.1 hp, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hn : (p.2 : ℂ) ≠ 0 := by exact_mod_cast h0
  field_simp
  ring

def slopeExt (u a : ℝ → ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  a p.1 0 + (p.2 : ℂ) * err u a p

theorem slopeExt_eq {a : ℝ → ℝ → ℂ} {t h : ℝ} (hu : u t 0 = 0) (hh : 0 < h) :
    u t h = (h : ℂ) * slopeExt u a (t,h) := by
  simp only [slopeExt, err, hu]
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp
  ring

theorem scale_N {h : ℝ} (hh : 0 < h) (z : ℂ) :
    N ((h : ℂ) * z) = (h : ℂ)^2 * N z := by
  simp only [N, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
    Complex.ofReal_mul]
  ring

def rate (u a v : ℝ → ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (diffQ v p + 4 * N (slopeExt u a (twiceStep p)) - 2 * N (slopeExt u a p)).re

theorem rate_cont {a : ℝ → ℝ → ℂ}
    (hc : ContinuousAt (err u a) (0,0)) (ha : ContinuousAt (fun p : ℝ × ℝ => a p.1 p.2) (0,0))
    (hv : ContinuousAt (diffQ v) (0,0)) : ContinuousAt (rate u a v) (0,0) := by
  have ha' : ContinuousAt (fun p : ℝ × ℝ => a p.1 0) (0,0) :=
    ha.comp (f := fun p : ℝ × ℝ => (p.1, (0:ℝ))) (x := (0,0)) (by fun_prop)
  have hs : ContinuousAt (slopeExt u a) (0,0) :=
    ha'.add ((Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).mul hc)
  have hs' := scale_cont hs
  have hN : Continuous N := Complex.continuous_ofReal.comp continuous_norm |>.mul continuous_id
  exact Complex.continuous_re.continuousAt.comp
    ((hv.add (continuousAt_const.mul (hN.continuousAt.comp hs'))).sub
      (continuousAt_const.mul (hN.continuousAt.comp hs)))

theorem rate_deriv {a : ℝ → ℝ → ℂ} {t h : ℝ} (hh : 0 < h) (ht : t ∈ Ioo (-T) T)
    (hu : u t 0 = 0) (he : Evol T u v) :
    HasDerivAt (fun r => (diffQ u (r,h)).im) (rate u a v (t,h)) t := by
  have hd := ((he t ht (2*h)).sub ((he t ht h).const_mul 2)).div_const ((h : ℂ)^2)
  have eq :
      (Complex.I * (v t (2*h) + N (u t (2*h))) - 2 * (Complex.I * (v t h + N (u t h)))) /
        (h : ℂ)^2 =
      Complex.I * (diffQ v (t,h) + 4 * N (slopeExt u a (twiceStep (t,h))) -
        2 * N (slopeExt u a (t,h))) := by
    have hh' : 0 < 2*h := by positivity
    rw [slopeExt_eq (a := a) hu hh', slopeExt_eq (a := a) hu hh, scale_N hh', scale_N hh]
    simp only [diffQ, twiceStep, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
    ring
  rw [eq] at hd
  have H := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_add, rate, diffQ] using! H

/- A uniform positive time derivative for h > 0 precludes a zero limit at
h = 0 for every fixed time. -/
theorem impossible_rate (hT : 0 < T) (F G : ℝ × ℝ → ℝ)
    (hf : ∀ t ∈ Ioo (-T) T, ContinuousAt F (t,0) ∧ F (t,0) = 0)
    (hg : ContinuousAt G (0,0)) (hg0 : G (0,0) = 2)
    (hd : ∀ h : ℝ, 0 < h → ∀ t ∈ Ioo (-T) T,
      HasDerivAt (fun r => F (r,h)) (G (t,h)) t) : False := by
  have h0 : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT, hT⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hg 1 one_pos
  obtain ⟨b, hbp, hbt⟩ := exists_between (lt_min hT hδ)
  obtain ⟨hbt, hbd⟩ := lt_min_iff.mp hbt
  have ht : ∀ t ∈ Icc 0 b, t ∈ Ioo (-T) T :=
    fun t h => ⟨h0.1.trans_le h.1, h.2.trans_lt hbt⟩
  have hbT := ht b (right_mem_Icc.mpr hbp.le)
  obtain ⟨d₁, hd₁, h₁⟩ := Metric.continuousAt_iff.mp (hf 0 h0).1 (b/2) (half_pos hbp)
  obtain ⟨d₂, hd₂, h₂⟩ := Metric.continuousAt_iff.mp (hf b hbT).1 (b/2) (half_pos hbp)
  obtain ⟨h, hh, hm⟩ := exists_between (lt_min hδ (lt_min hd₁ hd₂))
  rw [lt_min_iff, lt_min_iff] at hm
  have l := h₁ (x := (0,h)) (by simpa [Prod.dist_eq, abs_of_pos hh] using And.intro hd₁ hm.2.1)
  have r := h₂ (x := (b,h)) (by simpa [Prod.dist_eq, abs_of_pos hh] using And.intro hd₂ hm.2.2)
  rw [(hf 0 h0).2, Real.dist_eq, sub_zero, abs_lt] at l
  rw [(hf b hbT).2, Real.dist_eq, sub_zero, abs_lt] at r
  obtain ⟨c, hc, eq⟩ := exists_hasDerivAt_eq_slope (fun t => F (t,h)) (fun t => G (t,h))
    hbp (fun t h => (hd _ hh t (ht t h)).continuousAt.continuousWithinAt)
    (fun t h => hd _ hh t (ht t (Ioo_subset_Icc_self h)))
  have hc' := hb (x := (c,h)) (by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hc.1, abs_of_pos hh]
    exact max_lt (hc.2.trans hbd) hm.1)
  rw [hg0, Real.dist_eq, abs_lt] at hc'
  rw [sub_zero, eq_div_iff hbp.ne'] at eq
  have hi : 1 < G (c,h) := by linarith [hc'.1]
  linarith [mul_lt_mul_of_pos_right hi hbp, l.1, r.2]

theorem failure : ¬ LocalWP 5 1 := by
  intro h
  obtain ⟨T, ht, u, v, w, hi, hu, hv, he, hz⟩ := extract_solution h
  have h0 : (0 : ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr ht, ht⟩
  have hq := diffQ_cont h0 hv (fun t ht => (hz t ht).2.1) (hz 0 h0).2.2
  have hf : ∀ t ∈ Ioo (-T) T, ContinuousAt (fun p => (diffQ u p).im) (t,0) ∧
      (diffQ u (t,0)).im = 0 := by
    intro t ht'
    have hc := diffQ_cont ht' hu (fun r hr => (hz r hr).1) (hz t ht').2.1
    exact ⟨Complex.continuous_im.continuousAt.comp hc, by simp [diffQ]⟩
  obtain ⟨a, -, ha, hj, hd⟩ := hu
  have ha0 : a 0 0 = 1 := by
    have hx := (hd 0 h0 0).1
    rw [hi] at hx
    exact hx.unique (by simpa only [Real.cos_zero, Complex.ofReal_one] using! (Real.hasDerivAt_sin 0).ofReal_comp)
  have hc := err_cont h0 hj (hz 0 h0).2.1 hd
  refine impossible_rate ht _ (rate u a v) hf (rate_cont hc (ha 0 h0 0) hq) ?_
    (fun _ hh t ht' => rate_deriv hh ht' (hz t ht').1 he)
  norm_num [rate, diffQ, twiceStep, slopeExt, ha0, N]

end TorusNLS
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_317424_c2.main) := by
  intro h
  exact TorusNLS.failure (h 5 (by norm_num) 1 (Or.inl rfl))
