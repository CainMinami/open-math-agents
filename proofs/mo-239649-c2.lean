import OMAStatements.S_mo_239649_c2
import Mathlib

/-!
Write the integrand as `1/2` times the density plus the real part of `(P/Q)(x)/(x-i)^2`, `P = g + i f`.
Expand `P/Q` in partial fractions and integrate term by term with explicit logarithmic antiderivatives.
-/

namespace ChordMean

open Polynomial Filter Topology MeasureTheory

lemma sub_ne {a : ℂ} (ha : a.im ≠ 0) (x : ℝ) : (x : ℂ) - a ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact ha this

lemma tinv {l : Filter ℝ} (hl : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0)) :
    Tendsto (fun x : ℝ => ((x : ℂ))⁻¹) l (𝓝 0) := by
  have := (Complex.continuous_ofReal.tendsto 0).comp hl
  simpa [Function.comp_def] using this

lemma tinv_sub {l : Filter ℝ} (hl : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0)) (h0 : ∀ᶠ x : ℝ in l, x ≠ 0)
    (b : ℂ) : Tendsto (fun x : ℝ => ((x : ℂ) - b)⁻¹) l (𝓝 0) := by
  have h1 := tinv hl
  have h2 : Tendsto (fun x : ℝ => ((x : ℂ))⁻¹ * (1 - b * ((x : ℂ))⁻¹)⁻¹) l (𝓝 (0 * (1 - b * 0)⁻¹)) :=
    h1.mul ((tendsto_const_nhds.sub (h1.const_mul b)).inv₀ (by simp))
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [h0] with x hx
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [← mul_inv]
  congr 1
  field_simp

/-- logarithmic primitive of `1/(x-b)` -/
noncomputable def F (s : ℝ) (b : ℂ) (x : ℝ) : ℂ := Complex.log ((s : ℂ) * Complex.I * ((x : ℂ) - b))

lemma F_slit {s : ℝ} {b : ℂ} (h : 0 < s * b.im) (x : ℝ) :
    (s : ℂ) * Complex.I * ((x : ℂ) - b) ∈ Complex.slitPlane := by
  left
  simpa using h

lemma F_deriv {s : ℝ} {b : ℂ} (h : 0 < s * b.im) (x : ℝ) :
    HasDerivAt (F s b) (((x : ℂ) - b)⁻¹) x := by
  have h1 : HasDerivAt (fun y : ℝ => (s : ℂ) * Complex.I * ((y : ℂ) - b)) ((s : ℂ) * Complex.I * 1) x :=
    ((Complex.ofRealCLM.hasDerivAt (x := x)).sub_const b).const_mul _
  have h2 := h1.clog_real (F_slit h x)
  have hs : (s : ℂ) ≠ 0 := by
    have : s ≠ 0 := by rintro rfl; simp at h
    exact_mod_cast this
  have hb : b.im ≠ 0 := by intro h'; simp [h'] at h
  have := sub_ne hb x
  exact h2.congr_deriv (by field_simp)

lemma F_lim {s e : ℝ} {b : ℂ} {l : Filter ℝ} (hs : s ≠ 0)
    (hl : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0)) (he : ∀ᶠ x : ℝ in l, 0 < e * x) (hee : e * e = 1) :
    Tendsto (fun x => F s b x - (Real.log (e * x) : ℂ)) l (𝓝 (Complex.log ((s * e : ℝ) * Complex.I))) := by
  have h1 := tinv hl
  have h2 : Tendsto (fun x : ℝ => ((s * e : ℝ) : ℂ) * Complex.I * (1 - b * ((x : ℂ))⁻¹)) l
      (𝓝 (((s * e : ℝ) : ℂ) * Complex.I * (1 - b * 0))) :=
    (tendsto_const_nhds.sub (h1.const_mul b)).const_mul _
  rw [mul_zero, sub_zero, mul_one] at h2
  have he0 : e ≠ 0 := by rintro rfl; simp at hee
  have hsl : ((s * e : ℝ) : ℂ) * Complex.I ∈ Complex.slitPlane := by
    right
    simpa using ⟨hs, he0⟩
  refine (h2.clog hsl).congr' ?_
  have hne : ∀ᶠ x : ℝ in l, ((s * e : ℝ) : ℂ) * Complex.I * (1 - b * ((x : ℂ))⁻¹) ≠ 0 := by
    refine h2.eventually_ne ?_
    exact Complex.slitPlane_ne_zero hsl
  filter_upwards [he, hne] with x hx hn
  have hx0 : (x : ℂ) ≠ 0 := by
    have : x ≠ 0 := by rintro rfl; simp at hx
    exact_mod_cast this
  have h3 := Complex.log_ofReal_mul hx hn
  have hee' : (e : ℂ) * e = 1 := by exact_mod_cast hee
  have h4 : ((e * x : ℝ) : ℂ) * (((s * e : ℝ) : ℂ) * Complex.I * (1 - b * ((x : ℂ))⁻¹)) =
      (s : ℂ) * Complex.I * ((x : ℂ) - b) := by
    push_cast
    have : (e : ℂ) * x * (s * e * Complex.I * (1 - b * (x : ℂ)⁻¹)) =
      (e * e) * (s * Complex.I * (x - b * (x * (x : ℂ)⁻¹))) := by ring
    rw [this, hee', mul_inv_cancel₀ hx0]; ring
  rw [h4] at h3
  simp only [F]
  rw [h3]; ring

lemma norm_sq_inv (x : ℝ) : ‖(((x : ℂ) - Complex.I) ^ 2)⁻¹‖ = (1 + x ^ 2)⁻¹ := by
  rw [norm_inv, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

lemma int_sq : Integrable (fun x : ℝ => (((x : ℂ) - Complex.I) ^ 2)⁻¹) := by
  refine integrable_inv_one_add_sq.mono' ?_ (Eventually.of_forall fun x => (norm_sq_inv x).le)
  refine (Continuous.inv₀ (by fun_prop) fun x => pow_ne_zero 2 (sub_ne (by simp) x)).aestronglyMeasurable

lemma int_term {a : ℂ} (ha : a.im ≠ 0) :
    Integrable (fun x : ℝ => ((x : ℂ) - a)⁻¹ * (((x : ℂ) - Complex.I) ^ 2)⁻¹) := by
  refine int_sq.bdd_mul (c := |a.im|⁻¹) ?_ (Eventually.of_forall fun x => ?_)
  · exact (Continuous.inv₀ (by fun_prop) fun x => sub_ne ha x).aestronglyMeasurable
  · rw [norm_inv]
    refine inv_anti₀ (abs_pos.mpr ha) ?_
    have := Complex.abs_im_le_norm ((x : ℂ) - a)
    simpa using this

lemma top0 : ∀ᶠ x : ℝ in atTop, x ≠ 0 := eventually_ne_atTop 0
lemma bot0 : ∀ᶠ x : ℝ in atBot, x ≠ 0 := eventually_ne_atBot 0

lemma val_sq : ∫ x : ℝ, (((x : ℂ) - Complex.I) ^ 2)⁻¹ = 0 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -((y : ℂ) - Complex.I)⁻¹)
      ((((x : ℂ) - Complex.I) ^ 2)⁻¹) x := by
    intro x
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := x)).sub_const Complex.I)
    have h2 := (h1.inv (sub_ne (by simp) x)).neg
    exact h2.congr_deriv (by simp [neg_div])
  have := integral_of_hasDerivAt_of_tendsto hd int_sq
    (tinv_sub tendsto_inv_atBot_zero bot0 _).neg (tinv_sub tendsto_inv_atTop_zero top0 _).neg
  simpa using this

lemma val_cube : ∫ x : ℝ, ((x : ℂ) - Complex.I)⁻¹ * (((x : ℂ) - Complex.I) ^ 2)⁻¹ = 0 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -(1 / 2 : ℂ) * (((y : ℂ) - Complex.I)⁻¹) ^ 2)
      (((x : ℂ) - Complex.I)⁻¹ * (((x : ℂ) - Complex.I) ^ 2)⁻¹) x := by
    intro x
    have hn := sub_ne (a := Complex.I) (by simp) x
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := x)).sub_const Complex.I)
    have h2 := ((h1.inv hn).pow 2).const_mul (-(1 / 2 : ℂ))
    refine h2.congr_deriv ?_
    simp
    field_simp
  have := integral_of_hasDerivAt_of_tendsto hd (int_term (by simp))
    (((tinv_sub tendsto_inv_atBot_zero bot0 _).pow 2).const_mul _)
    (((tinv_sub tendsto_inv_atTop_zero top0 _).pow 2).const_mul _)
  simpa using this

lemma val_gen {a : ℂ} {s : ℝ} (hs : s = 1 ∨ s = -1) (ha : 0 < s * a.im) (hai : a ≠ Complex.I) :
    ∫ x : ℝ, ((x : ℂ) - a)⁻¹ * (((x : ℂ) - Complex.I) ^ 2)⁻¹ =
      ((Complex.log ((s : ℂ) * Complex.I) - Complex.log Complex.I) -
        (Complex.log (-(s : ℂ) * Complex.I) - Complex.log (-Complex.I))) * ((a - Complex.I) ^ 2)⁻¹ := by
  have him : a.im ≠ 0 := by intro h'; simp [h'] at ha
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hai' : a - Complex.I ≠ 0 := sub_ne_zero.mpr hai
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (F s a y - F 1 Complex.I y) * ((a - Complex.I) ^ 2)⁻¹ +
      (a - Complex.I)⁻¹ * ((y : ℂ) - Complex.I)⁻¹)
      (((x : ℂ) - a)⁻¹ * (((x : ℂ) - Complex.I) ^ 2)⁻¹) x := by
    intro x
    have hn := sub_ne (a := Complex.I) (by simp) x
    have hn' := sub_ne him x
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := x)).sub_const Complex.I)
    have h2 := (h1.inv hn).const_mul ((a - Complex.I)⁻¹)
    have h3 := (((F_deriv ha x).sub (F_deriv (s := 1) (b := Complex.I) (by simp) x)).mul_const
      (((a - Complex.I) ^ 2)⁻¹)).add h2
    refine h3.congr_deriv ?_
    simp
    field_simp
    ring
  have L : ∀ (e : ℝ) (l : Filter ℝ), Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0) → (∀ᶠ x : ℝ in l, 0 < e * x) →
      e * e = 1 → (∀ᶠ x : ℝ in l, x ≠ 0) →
      Tendsto (fun y : ℝ => (F s a y - F 1 Complex.I y) * ((a - Complex.I) ^ 2)⁻¹ +
      (a - Complex.I)⁻¹ * ((y : ℂ) - Complex.I)⁻¹) l (𝓝 ((Complex.log ((s * e : ℝ) * Complex.I) -
        Complex.log ((1 * e : ℝ) * Complex.I)) * ((a - Complex.I) ^ 2)⁻¹ + (a - Complex.I)⁻¹ * 0)) := by
    intro e l hl he hee h0
    have h1 := (F_lim (b := a) hs0 hl he hee).sub (F_lim (b := Complex.I) one_ne_zero hl he hee)
    refine Tendsto.add (Tendsto.mul_const _ (h1.congr fun x => by ring)) ?_
    exact (tinv_sub hl h0 _).const_mul _
  have := integral_of_hasDerivAt_of_tendsto hd (int_term him)
    (L (-1) atBot tendsto_inv_atBot_zero
      (by filter_upwards [eventually_lt_atBot 0] with x hx; linarith) (by norm_num) bot0)
    (L 1 atTop tendsto_inv_atTop_zero
      (by filter_upwards [eventually_gt_atTop 0] with x hx; linarith) (by norm_num) top0)
  rw [this]
  push_cast
  ring_nf

lemma val_term {a : ℂ} (ha : a.im ≠ 0) :
    ∫ x : ℝ, ((x : ℂ) - a)⁻¹ * (((x : ℂ) - Complex.I) ^ 2)⁻¹ =
      if a.im < 0 then -(2 * Real.pi * Complex.I) * ((a - Complex.I) ^ 2)⁻¹ else 0 := by
  split_ifs with h
  · rw [val_gen (s := -1) (Or.inr rfl) (by linarith) (by rintro rfl; norm_num at h)]
    have e1 : ((-1 : ℝ) : ℂ) * Complex.I = -Complex.I := by simp
    have e2 : -((-1 : ℝ) : ℂ) * Complex.I = Complex.I := by simp
    rw [e1, e2, Complex.log_I, Complex.log_neg_I]
    ring
  · by_cases hi : a = Complex.I
    · subst hi; exact val_cube
    · have : 0 < a.im := lt_of_le_of_ne (not_lt.mp h) (Ne.symm ha)
      rw [val_gen (s := 1) (Or.inl rfl) (by linarith) hi]
      simp

/-- Partial fractions for `P/Q` with `deg P ≤ deg Q`, `Q` separable. -/
lemma parfrac (P Q : ℂ[X]) (hQ : Q.Separable) (hd : P.natDegree ≤ Q.natDegree) :
    ∃ c : ℂ, ∀ x : ℂ, Q.eval x ≠ 0 → P.eval x / Q.eval x =
      c + ∑ a ∈ Q.roots.toFinset, P.eval a / (derivative Q).eval a * (x - a)⁻¹ := by
  classical
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have hn := nodup_roots hQ
  have hlc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ0
  have hcard : Q.roots.toFinset.card = Q.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hn, IsAlgClosed.card_roots_eq_natDegree]
  have hnod : Q = C Q.leadingCoeff * Lagrange.nodal Q.roots.toFinset id := by
    conv_lhs => rw [(IsAlgClosed.splits Q).eq_prod_roots]
    congr 1
    rw [Lagrange.nodal, Finset.prod_multiset_map_count]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [Multiset.count_eq_one_of_mem hn (Multiset.mem_toFinset.mp ha)]
    simp
  obtain ⟨c, hc⟩ : ∃ c : ℂ, P / Q = C c := by
    have : (P / Q).natDegree = 0 := by
      have hi : Q.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hlc
      rw [div_def, natDegree_C_mul hi, natDegree_divByMonic _ (monic_mul_leadingCoeff_inv hQ0),
        natDegree_mul_C hi]
      omega
    exact ⟨_, eq_C_of_natDegree_eq_zero this⟩
  have hdm := EuclideanDomain.div_add_mod P Q
  rw [hc] at hdm
  have hR : (P % Q).degree < Q.roots.toFinset.card := by
    rw [hcard, ← degree_eq_natDegree hQ0]
    exact EuclideanDomain.mod_lt P hQ0
  have hI := Lagrange.eq_interpolate (v := (id : ℂ → ℂ)) (Set.injOn_id _) hR
  have hval : ∀ a ∈ Q.roots.toFinset, (P % Q).eval a = P.eval a := by
    intro a ha
    have h0 : Q.eval a = 0 := (mem_roots hQ0).mp (Multiset.mem_toFinset.mp ha)
    conv_rhs => rw [← hdm]
    simp [h0]
  refine ⟨c, fun x hx => ?_⟩
  have hx' : ∀ i ∈ Q.roots.toFinset, x ≠ id i := by
    rintro i hi rfl
    exact hx ((mem_roots hQ0).mp (Multiset.mem_toFinset.mp hi))
  have hN : Q.eval x = Q.leadingCoeff * (Lagrange.nodal Q.roots.toFinset id).eval x := by
    conv_lhs => rw [hnod]
    simp
  have hN0 : (Lagrange.nodal Q.roots.toFinset (id : ℂ → ℂ)).eval x ≠ 0 := by
    intro h; rw [hN, h, mul_zero] at hx; exact hx rfl
  have hP : P.eval x = Q.eval x * c + (P % Q).eval x := by
    conv_lhs => rw [← hdm]
    simp
  have hRx : (P % Q).eval x / Q.eval x =
      ∑ a ∈ Q.roots.toFinset, P.eval a / (derivative Q).eval a * (x - a)⁻¹ := by
    rw [hI, Lagrange.eval_interpolate_not_at_node _ hx', hN, mul_comm Q.leadingCoeff,
      mul_div_mul_left _ _ hN0, Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hdQ : (derivative Q).eval a = Q.leadingCoeff *
        (derivative (Lagrange.nodal Q.roots.toFinset (id : ℂ → ℂ))).eval a := by
      conv_lhs => rw [hnod]
      simp
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal ha, id, hval a ha, hdQ]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hP, add_div, hRx, mul_div_cancel_left₀ _ hx]

lemma pointwise (F G x : ℝ) (h : F ^ 2 + G ^ 2 ≠ 0) :
    (F * 1 - x * G) ^ 2 / ((F ^ 2 + G ^ 2) * (x ^ 2 + 1 ^ 2)) * (1 / (Real.pi * (1 + x ^ 2))) =
      1 / (2 * Real.pi) * (1 + x ^ 2)⁻¹ + 1 / (2 * Real.pi) *
        ((((G : ℂ) + Complex.I * F) / ((G : ℂ) - Complex.I * F)) * (((x : ℂ) - Complex.I) ^ 2)⁻¹).re := by
  have hx : 1 + x ^ 2 ≠ 0 := by positivity
  have hx' : x ^ 2 + 1 ≠ 0 := by positivity
  have hc : ((G : ℂ) + Complex.I * F) / ((G : ℂ) - Complex.I * F) * (((x : ℂ) - Complex.I) ^ 2)⁻¹ =
      (((G : ℂ) + Complex.I * F) ^ 2 * ((x : ℂ) + Complex.I) ^ 2) *
        (((F ^ 2 + G ^ 2) * (1 + x ^ 2) ^ 2 : ℝ) : ℂ)⁻¹ := by
    have e1 : ((F : ℂ) ^ 2 + G ^ 2) = ((G : ℂ) + Complex.I * F) * ((G : ℂ) - Complex.I * F) := by
      linear_combination (F : ℂ) ^ 2 * Complex.I_sq
    have e2 : (1 + (x : ℂ) ^ 2) = ((x : ℂ) + Complex.I) * ((x : ℂ) - Complex.I) := by
      linear_combination Complex.I_sq
    have h' : ((F : ℂ) ^ 2 + G ^ 2) ≠ 0 := by exact_mod_cast h
    have h2 : (1 + (x : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hx
    rw [e1] at h'
    rw [e2] at h2
    push_cast
    rw [e1, e2]
    have a1 := left_ne_zero_of_mul h'
    have a2 := right_ne_zero_of_mul h'
    have a3 := left_ne_zero_of_mul h2
    have a4 := right_ne_zero_of_mul h2
    field_simp
  rw [hc, ← Complex.ofReal_inv, Complex.re_mul_ofReal]
  have hre : (((G : ℂ) + Complex.I * F) ^ 2 * ((x : ℂ) + Complex.I) ^ 2).re =
      (G ^ 2 - F ^ 2) * (x ^ 2 - 1) - 4 * G * F * x := by
    simp [pow_two]; ring
  rw [hre]
  have := Real.pi_ne_zero
  field_simp
  ring

end ChordMean

open Polynomial ChordMean MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_239649_c2.main := by
  intro f g hco hsep
  set Q := OMA.S_mo_239649_c2.Q f g with hQdef
  set P : ℂ[X] := g.map Complex.ofRealHom + C Complex.I * f.map Complex.ofRealHom with hPdef
  have evr : ∀ (p : ℝ[X]) (x : ℝ), (p.map Complex.ofRealHom).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
    intro p x
    have := eval_map_apply (f := Complex.ofRealHom) (p := p) x
    simpa using this
  have hQx : ∀ x : ℝ, Q.eval (x : ℂ) = ((g.eval x : ℝ) : ℂ) - Complex.I * ((f.eval x : ℝ) : ℂ) := by
    intro x; simp only [hQdef, OMA.S_mo_239649_c2.Q, eval_sub, eval_mul, eval_C, evr]
  have hPx : ∀ x : ℝ, P.eval (x : ℂ) = ((g.eval x : ℝ) : ℂ) + Complex.I * ((f.eval x : ℝ) : ℂ) := by
    intro x; simp only [hPdef, eval_add, eval_mul, eval_C, evr]
  have hnz : ∀ x : ℝ, f.eval x ^ 2 + g.eval x ^ 2 ≠ 0 := by
    intro x h
    obtain ⟨u, v, huv⟩ := hco
    have h1 : f.eval x = 0 := by nlinarith [sq_nonneg (f.eval x), sq_nonneg (g.eval x)]
    have h2 : g.eval x = 0 := by nlinarith [sq_nonneg (f.eval x), sq_nonneg (g.eval x)]
    have := congrArg (eval x) huv
    simp [h1, h2] at this
  have hQ0 : ∀ x : ℝ, Q.eval (x : ℂ) ≠ 0 := by
    intro x h
    rw [hQx] at h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact hnz x (by simp [h1, h2])
  have him : ∀ a ∈ Q.roots.toFinset, a.im ≠ 0 := by
    intro a ha h
    have h0 : Q.eval a = 0 := (mem_roots hsep.ne_zero).mp (Multiset.mem_toFinset.mp ha)
    have : a = (a.re : ℂ) := by apply Complex.ext <;> simp [h]
    rw [this] at h0
    exact hQ0 _ h0
  have hdeg : P.natDegree ≤ Q.natDegree := by
    have : P = Q.map (starRingEnd ℂ) := by
      ext n <;> simp [hPdef, hQdef, OMA.S_mo_239649_c2.Q, coeff_map]
    rw [this]
    exact natDegree_map_le
  obtain ⟨c, hc⟩ := parfrac P Q hsep hdeg
  have hPa : ∀ a ∈ Q.roots.toFinset, P.eval a = 2 * (g.map Complex.ofRealHom).eval a := by
    intro a ha
    have h0 : Q.eval a = 0 := (mem_roots hsep.ne_zero).mp (Multiset.mem_toFinset.mp ha)
    simp only [hQdef, OMA.S_mo_239649_c2.Q, eval_sub, eval_mul, eval_C] at h0
    simp only [hPdef, eval_add, eval_mul, eval_C]
    linear_combination -h0
  set A : ℂ → ℂ := fun a => P.eval a / (derivative Q).eval a with hA
  have hfun : ∀ x : ℝ, P.eval (x : ℂ) / Q.eval (x : ℂ) * (((x : ℂ) - Complex.I) ^ 2)⁻¹ =
      c * (((x : ℂ) - Complex.I) ^ 2)⁻¹ + ∑ a ∈ Q.roots.toFinset,
        A a * (((x : ℂ) - a)⁻¹ * (((x : ℂ) - Complex.I) ^ 2)⁻¹) := by
    intro x
    rw [hc _ (hQ0 x), add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by simp only [hA]; ring
  have i1 : Integrable (fun x : ℝ => ∑ a ∈ Q.roots.toFinset,
        A a * (((x : ℂ) - a)⁻¹ * (((x : ℂ) - Complex.I) ^ 2)⁻¹)) :=
    integrable_finsetSum _ fun a ha => (int_term (him a ha)).const_mul _
  have i2 : Integrable (fun x : ℝ => P.eval (x : ℂ) / Q.eval (x : ℂ) * (((x : ℂ) - Complex.I) ^ 2)⁻¹) := by
    simp_rw [hfun]
    exact (int_sq.const_mul c).add i1
  have hint : ∫ x : ℝ, P.eval (x : ℂ) / Q.eval (x : ℂ) * (((x : ℂ) - Complex.I) ^ 2)⁻¹ =
      -(2 * Real.pi * Complex.I) * ∑ a ∈ Q.roots.toFinset.filter (fun a : ℂ => a.im < 0),
        2 * (g.map Complex.ofRealHom).eval a / ((derivative Q).eval a * (a - Complex.I) ^ 2) := by
    simp_rw [hfun]
    rw [integral_add (int_sq.const_mul c) i1, integral_const_mul, val_sq, mul_zero, zero_add,
      integral_finsetSum _ fun a ha => (int_term (him a ha)).const_mul _, Finset.sum_filter,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [integral_const_mul, val_term (him a ha)]
    split_ifs with h
    · simp only [hA]; rw [hPa a ha]; simp only [div_eq_mul_inv, mul_inv]; ring
    · simp
  have hmain : OMA.S_mo_239649_c2.meanSqDisplacement f g = 1 / 2 +
      (∑ a ∈ Q.roots.toFinset.filter (fun a : ℂ => a.im < 0),
        2 * (g.map Complex.ofRealHom).eval a /
          ((derivative Q).eval a * (a - Complex.I) ^ 2)).im := by
    have hpt : ∀ x : ℝ, OMA.S_mo_239649_c2.chordSq (f.eval x, g.eval x) (x, 1) *
        (1 / (Real.pi * (1 + x ^ 2))) = 1 / (2 * Real.pi) * (1 + x ^ 2)⁻¹ + 1 / (2 * Real.pi) *
        (P.eval (x : ℂ) / Q.eval (x : ℂ) * (((x : ℂ) - Complex.I) ^ 2)⁻¹).re := by
      intro x
      rw [hPx, hQx]
      exact pointwise _ _ x (hnz x)
    have hre : ∫ x : ℝ, (P.eval (x : ℂ) / Q.eval (x : ℂ) * (((x : ℂ) - Complex.I) ^ 2)⁻¹).re =
        (∫ x : ℝ, P.eval (x : ℂ) / Q.eval (x : ℂ) * (((x : ℂ) - Complex.I) ^ 2)⁻¹).re :=
      integral_re i2
    have i3 : Integrable (fun x : ℝ =>
        (P.eval (x : ℂ) / Q.eval (x : ℂ) * (((x : ℂ) - Complex.I) ^ 2)⁻¹).re) := i2.re
    unfold OMA.S_mo_239649_c2.meanSqDisplacement
    simp_rw [hpt]
    rw [integral_add (integrable_inv_one_add_sq.const_mul _) (i3.const_mul _),
      integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq, hre, hint]
    have := Real.pi_ne_zero
    generalize (∑ a ∈ Q.roots.toFinset.filter (fun a : ℂ => a.im < 0),
        2 * (g.map Complex.ofRealHom).eval a /
          ((derivative Q).eval a * (a - Complex.I) ^ 2)) = S
    simp
    field_simp
  refine ⟨hmain, fun hall => ?_⟩
  rw [hmain, Finset.filter_eq_empty_iff.mpr]
  · simp
  · intro a ha
    exact not_lt.mpr (hall a (Multiset.mem_toFinset.mp ha)).le
