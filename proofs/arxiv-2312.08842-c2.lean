import OMAStatements.S_arxiv_2312_08842_c2

open OMA.S_arxiv_2312_08842_c2

namespace OMA.P_arxiv_2312_08842_c2

open Complex Filter Topology

theorem reg0 (s : Fin 0 → ℂ) : regular s = Set.univ := by
  ext u; simp [regular]

theorem poles0 (s kappa : Fin 0 → ℂ) (x : ℂ) : poles s kappa x = 0 := by simp [poles]

theorem poleCoeff0 (s kappa : Fin 0 → ℂ) (m : ℕ) : poleCoeff s kappa m = 0 := by simp [poleCoeff]

theorem hd_dx {f : ℂ → ℂ} (hf : Differentiable ℂ f) (w : ℂ) :
    HasDerivAt f (exp w * dx f w) w := by
  have h := (hf w).hasDerivAt
  have e : exp w * dx f w = deriv f w := by
    unfold dx
    rw [← mul_assoc, ← exp_add]; simp
  rw [e]; exact h

theorem diff_dx {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ (dx f) := by
  have h : Differentiable ℂ (deriv f) := by
    have := (hf.differentiableOn (s := Set.univ)).deriv isOpen_univ
    exact differentiableOn_univ.mp this
  unfold dx
  exact (differentiable_exp.comp differentiable_neg).mul h

noncomputable def T (k : ℝ) (nub C : ℂ) (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  C * exp (-(((k : ℂ) + 2) / 2 * u)) * f (((k : ℂ) + 3) * (u + nub))

theorem hd_lin (k : ℝ) (nub u : ℂ) :
    HasDerivAt (fun u : ℂ => ((k : ℂ) + 3) * (u + nub)) ((k : ℂ) + 3) u := by
  simpa using ((hasDerivAt_id u).add_const nub).const_mul ((k : ℂ) + 3)

theorem hd_exp (c u : ℂ) : HasDerivAt (fun u : ℂ => exp (-(c * u))) (exp (-(c * u)) * (-c)) u := by
  have h : HasDerivAt (fun u : ℂ => -(c * u)) (-c) u := by
    have h0 := ((hasDerivAt_id u).const_mul c).neg
    rw [mul_one] at h0
    exact h0
  exact h.cexp

theorem dxT (k : ℝ) (nub C : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (u : ℂ) :
    dx (T k nub C f) u = C * exp (-(((k : ℂ) + 2) / 2 * u)) * exp (-u) *
      (-(((k : ℂ) + 2) / 2) * f (((k : ℂ) + 3) * (u + nub))
        + ((k : ℂ) + 3) * exp (((k : ℂ) + 3) * (u + nub)) * dx f (((k : ℂ) + 3) * (u + nub))) := by
  have h1 := ((hd_exp (((k : ℂ) + 2) / 2) u).const_mul C).mul
    ((hd_dx hf (((k : ℂ) + 3) * (u + nub))).comp u (hd_lin k nub u))
  have h2 : deriv (T k nub C f) u = _ := HasDerivAt.deriv h1
  rw [dx, h2]
  simp only [Function.comp]
  ring

theorem dxdxT (k : ℝ) (nub C : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (u : ℂ) :
    dx (dx (T k nub C f)) u = C * exp (-(((k : ℂ) + 2) / 2 * u)) * exp (-u) ^ 2 *
      (((k : ℂ) + 2) / 2 * (((k : ℂ) + 2) / 2 + 1) * f (((k : ℂ) + 3) * (u + nub))
        + ((k : ℂ) + 3) ^ 2 * exp (((k : ℂ) + 3) * (u + nub)) ^ 2
          * dx (dx f) (((k : ℂ) + 3) * (u + nub))) := by
  have hl := hd_lin k nub u
  have e1 : HasDerivAt (fun u : ℂ => exp (-u)) (exp (-u) * (-1)) u := (hasDerivAt_neg u).cexp
  have h1 := (((hd_exp (((k : ℂ) + 2) / 2) u).const_mul C).mul e1).mul
    ((((hd_dx hf (((k : ℂ) + 3) * (u + nub))).comp u hl).const_mul (-(((k : ℂ) + 2) / 2))).add
      ((hl.cexp.const_mul ((k : ℂ) + 3)).mul
        ((hd_dx (diff_dx hf) (((k : ℂ) + 3) * (u + nub))).comp u hl)))
  have h2 : deriv (dx (T k nub C f)) u = _ :=
    (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => dxT k nub C hf x)).deriv
  rw [dx, h2]
  simp only [Function.comp, Pi.add_apply, Pi.mul_apply]
  ring

theorem wrT (k : ℝ) (nub C D : ℂ) {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (u : ℂ) :
    wr (T k nub C f) (T k nub D g) u
      = C * D * ((k : ℂ) + 3) * exp (((k : ℂ) + 3) * nub) * wr f g (((k : ℂ) + 3) * (u + nub)) := by
  have e : exp (-(((k : ℂ) + 2) / 2 * u)) ^ 2 * exp (-u) * exp (((k : ℂ) + 3) * (u + nub))
      = exp (((k : ℂ) + 3) * nub) := by
    simp only [← exp_nat_mul, ← exp_add]
    congr 1; push_cast; ring
  rw [← e]
  unfold wr
  rw [dxT k nub C hf, dxT k nub D hg]
  unfold T
  ring

theorem k3 {k : ℝ} (hk : -2 < k) : ((k : ℂ) + 3) ≠ 0 := by
  have : ((k + 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : k + 3 ≠ 0)
  simpa using this

theorem expnu {k : ℝ} (hk : -2 < k) {nu nub : ℂ}
    (hnu : nu = (Real.log (k + 3) : ℂ) + ((k : ℂ) + 3) / 2 * nub) :
    exp nu = ((k : ℂ) + 3) * exp (((k : ℂ) + 3) / 2 * nub) := by
  rw [hnu, exp_add, ← ofReal_exp, Real.exp_log (by linarith)]
  push_cast; ring

theorem pot {k : ℝ} (hk : -2 < k) {l nu nub lb : ℂ} {kb : ℝ}
    (hnu : nu = (Real.log (k + 3) : ℂ) + ((k : ℂ) + 3) / 2 * nub)
    (hkb : (kb : ℂ) = ((k : ℂ) + 2) / ((k : ℂ) + 3))
    (hlb : l + 1 / 2 = ((k : ℂ) + 3) * (lb + 1 / 2)) (s z : Fin 0 → ℂ) (u : ℂ) :
    exp (-u) ^ 2 * (((k : ℂ) + 2) / 2 * (((k : ℂ) + 2) / 2 + 1)
      + ((k : ℂ) + 3) ^ 2 * exp (((k : ℂ) + 3) * (u + nub)) ^ 2
        * potB kb lb nub z (((k : ℂ) + 3) * (u + nub))) = potG k l nu s u := by
  have h3 := k3 hk
  unfold potB potG
  rw [poles0, poles0, expnu hk hnu]
  have hl : l = ((k : ℂ) + 3) * (lb + 1 / 2) - 1 / 2 := by linear_combination hlb
  have hw := exp_ne_zero (((k : ℂ) + 3) * (u + nub))
  have hu := exp_ne_zero u
  have a1 : exp (-u) ^ 2 * exp (((k : ℂ) + 3) * (u + nub))
      = exp (((k : ℂ) + 3) / 2 * nub) ^ 2 * (exp (k * u) * exp u) := by
    simp only [← exp_nat_mul, ← exp_add]
    congr 1; push_cast; ring
  have a2 : exp (-u) ^ 2 * (exp nub * exp (((kb : ℂ) - 2) * (((k : ℂ) + 3) * (u + nub)))
        * exp (((k : ℂ) + 3) * (u + nub)) ^ 2)
      = exp (((k : ℂ) + 3) / 2 * nub) ^ 2 * exp (k * u) := by
    simp only [← exp_nat_mul, ← exp_add]
    congr 1; rw [hkb]; push_cast; field_simp; ring
  have a3 : exp (-u) ^ 2 = 1 / exp u ^ 2 := by rw [exp_neg]; field_simp
  have a4 : exp (((k : ℂ) + 3) * (u + nub)) ^ 2
      * (lb * (lb + 1) / exp (((k : ℂ) + 3) * (u + nub)) ^ 2 + 1 / exp (((k : ℂ) + 3) * (u + nub))
        - exp nub * exp (((kb : ℂ) - 2) * (((k : ℂ) + 3) * (u + nub))) + 0)
      = lb * (lb + 1) + exp (((k : ℂ) + 3) * (u + nub))
        - exp nub * exp (((kb : ℂ) - 2) * (((k : ℂ) + 3) * (u + nub)))
          * exp (((k : ℂ) + 3) * (u + nub)) ^ 2 := by
    field_simp; ring
  rw [mul_assoc (((k : ℂ) + 3) ^ 2), a4]
  have a5 : l * (l + 1) / exp u ^ 2 = l * (l + 1) * exp (-u) ^ 2 := by rw [a3]; ring
  rw [a5, hl]
  linear_combination ((k : ℂ) + 3) ^ 2 * a1 - ((k : ℂ) + 3) ^ 2 * a2

theorem T_surj {k : ℝ} (hk : -2 < k) (nub : ℂ) {C : ℂ} (hC : C ≠ 0) (g : ℂ → ℂ) :
    ∃ f, T k nub C f = g ∧ (Differentiable ℂ g → Differentiable ℂ f) := by
  have h3 := k3 hk
  refine ⟨fun w => C⁻¹ * exp (((k : ℂ) + 2) / 2 * (w / ((k : ℂ) + 3) - nub))
    * g (w / ((k : ℂ) + 3) - nub), ?_, ?_⟩
  · funext u
    have e : ((k : ℂ) + 3) * (u + nub) / ((k : ℂ) + 3) - nub = u := by field_simp; ring
    simp only [T, e, exp_neg]
    have := exp_ne_zero (((k : ℂ) + 2) / 2 * u)
    field_simp
  · intro hg
    have hl : Differentiable ℂ (fun w : ℂ => w / ((k : ℂ) + 3) - nub) := by fun_prop
    exact ((differentiable_exp.comp (hl.const_mul _)).const_mul _).mul (hg.comp hl)

theorem T_diff (k : ℝ) (nub C : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (T k nub C f) := by
  have hl : Differentiable ℂ (fun u : ℂ => ((k : ℂ) + 3) * (u + nub)) := by fun_prop
  have h2 : Differentiable ℂ (fun u : ℂ => C * exp (-(((k : ℂ) + 2) / 2 * u))) := by fun_prop
  exact h2.mul (hf.comp hl)

theorem w_surj {k : ℝ} (hk : -2 < k) (nub w : ℂ) : ∃ u, ((k : ℂ) + 3) * (u + nub) = w :=
  ⟨w / ((k : ℂ) + 3) - nub, by have := k3 hk; field_simp; ring⟩

theorem solT {k : ℝ} (hk : -2 < k) {l nu nub lb : ℂ} {kb : ℝ}
    (hnu : nu = (Real.log (k + 3) : ℂ) + ((k : ℂ) + 3) / 2 * nub)
    (hkb : (kb : ℂ) = ((k : ℂ) + 2) / ((k : ℂ) + 3))
    (hlb : l + 1 / 2 = ((k : ℂ) + 3) * (lb + 1 / 2)) (s z : Fin 0 → ℂ)
    {C : ℂ} (hC : C ≠ 0) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    IsSolution (regular z) (potB kb lb nub z) f ↔
      IsSolution (regular s) (potG k l nu s) (T k nub C f) := by
  have h3 := k3 hk
  have key : ∀ u, dx (dx (T k nub C f)) u - potG k l nu s u * T k nub C f u
      = C * exp (-(((k : ℂ) + 2) / 2 * u)) * exp (-u) ^ 2
        * (((k : ℂ) + 3) ^ 2 * exp (((k : ℂ) + 3) * (u + nub)) ^ 2)
        * (dx (dx f) (((k : ℂ) + 3) * (u + nub))
          - potB kb lb nub z (((k : ℂ) + 3) * (u + nub)) * f (((k : ℂ) + 3) * (u + nub))) := by
    intro u
    rw [dxdxT k nub C hf, ← pot hk hnu hkb hlb s z u]
    unfold T; ring
  unfold IsSolution
  rw [reg0, reg0]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨(T_diff k nub C hf).differentiableOn, fun u _ => ?_⟩
    have := key u
    rw [h _ (Set.mem_univ _), sub_self, mul_zero] at this
    exact sub_eq_zero.mp this
  · rintro ⟨-, h⟩
    refine ⟨hf.differentiableOn, fun w _ => ?_⟩
    obtain ⟨u, rfl⟩ := w_surj hk nub w
    have := key u
    rw [h _ (Set.mem_univ _), sub_self] at this
    have h0 : C * exp (-(((k : ℂ) + 2) / 2 * u)) * exp (-u) ^ 2
        * (((k : ℂ) + 3) ^ 2 * exp (((k : ℂ) + 3) * (u + nub)) ^ 2) ≠ 0 := by
      have := exp_ne_zero (-(((k : ℂ) + 2) / 2 * u))
      have := exp_ne_zero (-u)
      have := exp_ne_zero (((k : ℂ) + 3) * (u + nub))
      positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left h0)

/-! Sibuya solutions -/

theorem action_eq {k : ℝ} (hk : -2 < k) {nu nub : ℂ} {kb : ℝ}
    (hnu : nu = (Real.log (k + 3) : ℂ) + ((k : ℂ) + 3) / 2 * nub)
    (hkb : kb = (k + 2) / (k + 3)) (u : ℂ) :
    exp nu * actionG k u = actionB kb nub (((k : ℂ) + 3) * (u + nub)) := by
  have h3 := k3 hk
  have h3r : k + 3 ≠ 0 := by linarith
  have h1 : 1 - kb = 1 / (k + 3) := by rw [hkb]; field_simp; ring
  have h1c : (1 : ℂ) - (kb : ℂ) = 1 / ((k : ℂ) + 3) := by
    have := congrArg (fun x : ℝ => (x : ℂ)) h1
    push_cast at this; exact this
  have ha : 1 / (2 * (1 - kb)) = (k + 3) / 2 := by rw [h1]; field_simp
  unfold actionB actionG
  simp only [ha]
  have hsum : ∀ S : Finset ℕ,
      ∑ j ∈ S, (sqrtCoeff j : ℂ) * (exp nub ^ j
          * exp (-(j : ℂ) * (1 - kb) * (((k : ℂ) + 3) * (u + nub)))) / (1 - (j : ℂ) / (((k + 3) / 2 : ℝ) : ℂ))
      = ∑ j ∈ S, (sqrtCoeff j : ℂ) * exp (-(j : ℂ) * u) / (1 - (j : ℂ) / (((k + 3) / 2 : ℝ) : ℂ)) := by
    intro S
    refine Finset.sum_congr rfl fun j _ => ?_
    have : exp nub ^ j * exp (-(j : ℂ) * (1 - kb) * (((k : ℂ) + 3) * (u + nub)))
        = exp (-(j : ℂ) * u) := by
      rw [← exp_nat_mul, ← exp_add, h1c]
      congr 1; field_simp; ring
    rw [this]
  simp only [hsum]
  have hlead : exp nu * (1 / (((k + 3) / 2 : ℝ) : ℂ) * exp ((((k + 3) / 2 : ℝ) : ℂ) * u))
      = 2 * exp (((k : ℂ) + 3) * (u + nub) / 2) := by
    rw [expnu hk hnu]
    have : exp (((k : ℂ) + 3) * (u + nub) / 2)
        = exp (((k : ℂ) + 3) / 2 * nub) * exp ((((k + 3) / 2 : ℝ) : ℂ) * u) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [this]; push_cast; field_simp
  split_ifs with hif
  · have hlog : exp nu * u = exp nub ^ ⌊(k + 3) / 2⌋₊
        * (((k : ℂ) + 3) * (u + nub) - nub / (1 - kb)) := by
      rw [expnu hk hnu, ← exp_nat_mul, h1c]
      have : ((⌊(k + 3) / 2⌋₊ : ℕ) : ℂ) = ((k : ℂ) + 3) / 2 := by
        have := congrArg (fun x : ℝ => (x : ℂ)) hif
        push_cast at this; exact this
      rw [this]; field_simp; ring
    rw [mul_add, ← mul_assoc, hlead]
    linear_combination (sqrtCoeff ⌊(k + 3) / 2⌋₊ : ℂ) * hlog
  · rw [← mul_assoc, hlead]

theorem tendsto_lin {α : Type*} {c : ℝ} (hc : 0 < c) (r : ℝ) (F : ℝ → α) (L : Filter α) :
    Tendsto (fun t : ℝ => F (c * (t + r))) atTop L ↔ Tendsto F atTop L := by
  constructor
  · intro h
    have h2 : Tendsto (fun t : ℝ => t / c - r) atTop atTop :=
      tendsto_atTop_add_const_right _ (-r) (tendsto_id.atTop_div_const hc)
    have h3 := h.comp h2
    refine h3.congr fun t => ?_
    simp only [Function.comp]
    congr 1; field_simp; ring
  · intro h
    exact h.comp ((tendsto_atTop_add_const_right _ r tendsto_id).const_mul_atTop hc)

theorem E0 {c : ℝ} (hc : 0 < c) : Tendsto (fun t : ℝ => exp (-(c : ℂ) * t)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have h2 := (continuous_ofReal.tendsto 0).comp h
  simp only [ofReal_zero] at h2
  refine h2.congr fun t => ?_
  simp [Function.comp]

theorem sibT {k : ℝ} (hk : -2 < k) {l nu nub lb : ℂ} {kb : ℝ}
    (hnu : nu = (Real.log (k + 3) : ℂ) + ((k : ℂ) + 3) / 2 * nub)
    (hkb : kb = (k + 2) / (k + 3))
    (hlb : l + 1 / 2 = ((k : ℂ) + 3) * (lb + 1 / 2)) (s z : Fin 0 → ℂ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    IsSibuyaB kb lb nub z f ↔
      IsSibuyaG k l nu s (T k nub (exp (-(((k : ℂ) + 3) / 4 * nub))) f) := by
  have h3 := k3 hk
  have h3r : 0 < k + 3 := by linarith
  have hkbc : (kb : ℂ) = ((k : ℂ) + 2) / ((k : ℂ) + 3) := by rw [hkb]; push_cast; rfl
  have him : nu.im = (k + 3) / 2 * nub.im := by
    have : nu = ((Real.log (k + 3) + (k + 3) / 2 * nub.re : ℝ) : ℂ)
        + (((k + 3) / 2 * nub.im : ℝ) : ℂ) * I := by
      rw [hnu]
      conv_lhs => rw [← re_add_im nub]
      push_cast; ring
    rw [this]; simp
  set ray : ℝ → ℂ := fun t => (t : ℂ) - ((2 / (k + 3) * nu.im : ℝ) : ℂ) * I with hray
  have hw : ∀ t : ℝ, ((k : ℂ) + 3) * (ray t + nub) = (((k + 3) * (t + nub.re) : ℝ) : ℂ) := by
    intro t
    have : 2 / (k + 3) * nu.im = nub.im := by rw [him]; field_simp
    simp only [hray, this]
    conv_lhs => rw [← re_add_im nub]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    push_cast; ring
  set F1 : ℝ → ℂ := fun t => exp (-((t : ℂ) / 4)) * exp (actionB kb nub t) * f t with hF1
  set F2 : ℝ → ℂ := fun t => exp ((t : ℂ) / 4) * exp (actionB kb nub t) * dx f t with hF2
  have g1 : ∀ t : ℝ, exp (((k : ℂ) + 1) / 4 * ray t) * exp (exp nu * actionG k (ray t))
      * T k nub (exp (-(((k : ℂ) + 3) / 4 * nub))) f (ray t) = F1 ((k + 3) * (t + nub.re)) := by
    intro t
    simp only [hF1]
    rw [action_eq hk hnu hkb, ← hw t]
    have : exp (((k : ℂ) + 1) / 4 * ray t) * (exp (-(((k : ℂ) + 3) / 4 * nub))
        * exp (-(((k : ℂ) + 2) / 2 * ray t))) = exp (-(((k : ℂ) + 3) * (ray t + nub) / 4)) := by
      simp only [← exp_add]; congr 1; ring
    rw [← this]; unfold T; ring
  have g2 : ∀ t : ℝ, exp (-(((k : ℂ) + 1) / 4 * ray t)) * exp (exp nu * actionG k (ray t))
      * dx (T k nub (exp (-(((k : ℂ) + 3) / 4 * nub))) f) (ray t)
      = -(((k : ℂ) + 2) / 2) * exp (-(((k : ℂ) + 3) / 2 * ray t)) * F1 ((k + 3) * (t + nub.re))
        + exp nu * F2 ((k + 3) * (t + nub.re)) := by
    intro t
    simp only [hF1, hF2]
    rw [action_eq hk hnu hkb, ← hw t, dxT k nub _ hf, expnu hk hnu]
    have a1 : exp (-(((k : ℂ) + 1) / 4 * ray t)) * (exp (-(((k : ℂ) + 3) / 4 * nub))
        * exp (-(((k : ℂ) + 2) / 2 * ray t)) * exp (-ray t))
        = exp (-(((k : ℂ) + 3) / 2 * ray t)) * exp (-(((k : ℂ) + 3) * (ray t + nub) / 4)) := by
      simp only [← exp_add]; congr 1; ring
    have a2 : exp (-(((k : ℂ) + 1) / 4 * ray t)) * (exp (-(((k : ℂ) + 3) / 4 * nub))
        * exp (-(((k : ℂ) + 2) / 2 * ray t)) * exp (-ray t)) * exp (((k : ℂ) + 3) * (ray t + nub))
        = exp (((k : ℂ) + 3) / 2 * nub) * exp (((k : ℂ) + 3) * (ray t + nub) / 4) := by
      simp only [← exp_add]; congr 1; ring
    linear_combination (-(((k : ℂ) + 2) / 2) * f (((k : ℂ) + 3) * (ray t + nub))
        * exp (actionB kb nub (((k : ℂ) + 3) * (ray t + nub)))) * a1
      + (((k : ℂ) + 3) * dx f (((k : ℂ) + 3) * (ray t + nub))
        * exp (actionB kb nub (((k : ℂ) + 3) * (ray t + nub)))) * a2
  have hdec : Tendsto (fun t : ℝ => -(((k : ℂ) + 2) / 2) * exp (-(((k : ℂ) + 3) / 2 * ray t)))
      atTop (𝓝 0) := by
    have h := (E0 (c := (k + 3) / 2) (by linarith)).const_mul
      (-(((k : ℂ) + 2) / 2) * exp (((k : ℂ) + 3) / 2 * (((2 / (k + 3) * nu.im : ℝ) : ℂ) * I)))
    rw [mul_zero] at h
    refine h.congr fun t => ?_
    rw [mul_assoc, ← exp_add]
    simp only [hray]
    congr 2; push_cast; ring
  have hnu0 := exp_ne_zero nu
  show (_ ∧ Tendsto F1 atTop (𝓝 1) ∧ Tendsto F2 atTop (𝓝 (-1))) ↔ (_ ∧ Tendsto _ _ _ ∧ Tendsto _ _ _)
  rw [← solT hk hnu hkbc hlb s z (exp_ne_zero _) hf]
  refine and_congr_right fun _ => ?_
  rw [tendsto_congr g1, tendsto_congr g2, tendsto_lin h3r nub.re F1]
  refine and_congr_right fun hl1 => ?_
  have hz := hdec.mul ((tendsto_lin h3r nub.re F1 _).mpr hl1)
  rw [zero_mul] at hz
  constructor
  · intro h
    have := hz.add (((tendsto_lin h3r nub.re F2 _).mpr h).const_mul (exp nu))
    simpa using this
  · intro h
    rw [← tendsto_lin h3r nub.re F2]
    have := (h.sub hz).const_mul (exp nu)⁻¹
    have e : (exp nu)⁻¹ * (-exp nu - 0) = -1 := by field_simp; simp
    rw [e] at this
    refine this.congr fun t => ?_
    field_simp; ring

/-! Frobenius solutions -/

def Gen (k : ℝ) (l sigma : ℂ) : Prop :=
  ∀ j n : ℕ, (j, n) ≠ (0, 0) →
    (((k : ℂ) + 2) * n + j) * (((k : ℂ) + 2) * n + j + sigma * (2 * l + 1)) ≠ 0

theorem gen_of {k : ℝ} (hk : -2 < k) {l sigma : ℂ} (hl : -(1 / 2) < l.re)
    (hs : sigma = 1 ∨ (sigma = -1 ∧ ∀ i j : ℕ, 2 * l + 1 ≠ ((k : ℂ) + 2) * i + j)) :
    Gen k l sigma := by
  intro j n hjn
  have hk2 : 0 < k + 2 := by linarith
  have hnn : 0 ≤ (k + 2) * n + j := by positivity
  have hpos : 0 < (k + 2) * n + j := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rcases Nat.eq_zero_or_pos j with h' | h'
      · subst h; subst h'; exact absurd rfl hjn
      · have : (0 : ℝ) < j := by exact_mod_cast h'
        positivity
    · have : (0 : ℝ) < n := by exact_mod_cast h
      positivity
  have hc : (((k : ℂ) + 2) * n + j) = (((k + 2) * n + j : ℝ) : ℂ) := by push_cast; ring
  refine mul_ne_zero ?_ ?_
  · rw [hc]; exact_mod_cast hpos.ne'
  · rcases hs with rfl | ⟨rfl, h⟩
    · intro h0
      rw [hc] at h0
      have := congrArg Complex.re h0
      simp only [add_re, ofReal_re, one_mul, mul_re, zero_re, one_re, re_ofNat, im_ofNat] at this
      linarith
    · intro h0
      exact h n j (by linear_combination -h0)

theorem a_zero {k : ℝ} {l sigma : ℂ} (hg : Gen k l sigma) (s : Fin 0 → ℂ) {a : ℕ → ℕ → ℂ}
    (ha : RecursionG k l sigma s a) : ∀ m j, m < j → a j m = 0 := by
  intro m
  induction m with
  | zero =>
    intro j hj
    have h := ha.2 j 0
    simp only [poleCoeff0] at h
    simp only [Nat.le_zero, one_ne_zero, and_false, if_false, zero_mul, Finset.sum_const_zero,
      sub_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (hg j 0 (by simp; omega))
  | succ m ih =>
    intro j hj
    have h := ha.2 j (m + 1)
    simp only [poleCoeff0, zero_mul, Finset.sum_const_zero, Nat.add_sub_cancel] at h
    rw [ih j (by omega), ih (j - 1) (by omega)] at h
    simp only [ite_self, sub_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (hg j (m + 1) (by simp))

theorem fac {k : ℝ} (hk : -2 < k) {l lb sigma : ℂ} {kb : ℝ}
    (hkb : (kb : ℂ) = ((k : ℂ) + 2) / ((k : ℂ) + 3))
    (hlb : l + 1 / 2 = ((k : ℂ) + 3) * (lb + 1 / 2)) (j n : ℕ) :
    (((k : ℂ) + 2) * ((j + n : ℕ) : ℂ) + j)
        * (((k : ℂ) + 2) * ((j + n : ℕ) : ℂ) + j + sigma * (2 * l + 1))
      = ((k : ℂ) + 3) ^ 2 * (((kb : ℂ) * n + j) * ((kb : ℂ) * n + j + sigma * (2 * lb + 1))) := by
  have h3 := k3 hk
  have e1 : ((k : ℂ) + 2) * ((j + n : ℕ) : ℂ) + j = ((k : ℂ) + 3) * ((kb : ℂ) * n + j) := by
    rw [hkb]; push_cast; field_simp; ring
  have e2 : 2 * l + 1 = ((k : ℂ) + 3) * (2 * lb + 1) := by linear_combination 2 * hlb
  rw [e1, e2]; ring

theorem rec_iff {k : ℝ} (hk : -2 < k) {l lb sigma : ℂ} {kb : ℝ}
    (hkb : (kb : ℂ) = ((k : ℂ) + 2) / ((k : ℂ) + 3))
    (hlb : l + 1 / 2 = ((k : ℂ) + 3) * (lb + 1 / 2)) (s z : Fin 0 → ℂ) {a b : ℕ → ℕ → ℂ}
    (h0 : ∀ m j, m < j → a j m = 0)
    (hab : ∀ j n, b j n = (((k : ℂ) + 3) ^ 2) ^ (j + n) * a j (j + n)) :
    RecursionG k l sigma s a ↔ RecursionB kb lb sigma z b := by
  have h3 := k3 hk
  unfold RecursionG RecursionB
  simp only [poleCoeff0, zero_mul, Finset.sum_const_zero, add_zero]
  have key : ∀ j n : ℕ,
      ((((k : ℂ) + 2) * ((j + n : ℕ) : ℂ) + j)
        * (((k : ℂ) + 2) * ((j + n : ℕ) : ℂ) + j + sigma * (2 * l + 1)) * a j (j + n)
        = (if 1 ≤ j ∧ 1 ≤ j + n then a (j - 1) (j + n - 1) else 0)
          - (if 1 ≤ j + n then a j (j + n - 1) else 0)) ↔
      (((kb : ℂ) * n + j) * ((kb : ℂ) * n + j + sigma * (2 * lb + 1)) * b j n
      = (if 1 ≤ j then b (j - 1) n else 0) - (if 1 ≤ n then b j (n - 1) else 0)) := by
    intro j n
    rw [fac hk hkb hlb]
    have q : (((k : ℂ) + 3) ^ 2) ^ (j + n) ≠ 0 := by positivity
    have r1 : (((k : ℂ) + 3) ^ 2) ^ (j + n)
        * (if 1 ≤ j ∧ 1 ≤ j + n then a (j - 1) (j + n - 1) else 0)
        = ((k : ℂ) + 3) ^ 2 * (if 1 ≤ j then b (j - 1) n else 0) := by
      rcases j with _ | j
      · simp
      · have : j + 1 + n - 1 = j + n := by omega
        simp only [this, hab, Nat.add_sub_cancel]
        rw [if_pos (by omega), if_pos (by omega)]
        ring
    have r2 : (((k : ℂ) + 3) ^ 2) ^ (j + n)
        * (if 1 ≤ j + n then a j (j + n - 1) else 0)
        = ((k : ℂ) + 3) ^ 2 * (if 1 ≤ n then b j (n - 1) else 0) := by
      rcases n with _ | n
      · rcases j with _ | j
        · simp
        · rw [h0 (j + 1 + 0 - 1) (j + 1) (by omega)]; simp
      · have : j + (n + 1) - 1 = j + n := by omega
        simp only [this, hab, Nat.add_sub_cancel]
        rw [if_pos (by omega), if_pos (by omega)]
        ring
    have p : ((k : ℂ) + 3) ^ 2 ≠ 0 := by positivity
    rw [← mul_right_inj' q, mul_sub, r1, r2, ← mul_right_inj' p (b := _ * b j n), hab j n]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  refine and_congr ?_ ?_
  · rw [hab 0 0]; simp
  · constructor
    · intro h j n
      exact (key j n).mp (h j (j + n))
    · intro h j m
      rcases lt_or_ge m j with hm | hm
      · rw [h0 m j hm]
        rcases m with _ | m
        · simp
        · rw [h0 (m + 1 - 1) j (by omega), h0 (m + 1 - 1) (j - 1) (by omega)]; simp
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
        exact (key j n).mpr (h j n)

theorem frobT {k : ℝ} (hk : -2 < k) {l nu nub lb sigma : ℂ} {kb : ℝ}
    (hg : Gen k l sigma)
    (hnu : nu = (Real.log (k + 3) : ℂ) + ((k : ℂ) + 3) / 2 * nub)
    (hkb : (kb : ℂ) = ((k : ℂ) + 2) / ((k : ℂ) + 3))
    (hlb : l + 1 / 2 = ((k : ℂ) + 3) * (lb + 1 / 2)) (s z : Fin 0 → ℂ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    IsFrobeniusB kb lb nub sigma z f ↔
      IsFrobeniusG k l nu sigma s
        (T k nub (exp (-((1 / 2 + sigma * (lb + 1 / 2)) * (((k : ℂ) + 3) * nub)))) f) := by
  have h3 := k3 hk
  have h3r : 0 < k + 3 := by linarith
  unfold IsFrobeniusB IsFrobeniusG
  rw [← solT hk hnu hkb hlb s z (exp_ne_zero _) hf]
  refine and_congr_right fun _ => ?_
  have hval : ∀ u : ℂ, exp (-((1 / 2 + sigma * (l + 1 / 2)) * u))
      * T k nub (exp (-((1 / 2 + sigma * (lb + 1 / 2)) * (((k : ℂ) + 3) * nub)))) f u
      = exp (-((1 / 2 + sigma * (lb + 1 / 2)) * (((k : ℂ) + 3) * (u + nub))))
        * f (((k : ℂ) + 3) * (u + nub)) := by
    intro u
    unfold T
    have : exp (-((1 / 2 + sigma * (l + 1 / 2)) * u))
      * (exp (-((1 / 2 + sigma * (lb + 1 / 2)) * (((k : ℂ) + 3) * nub)))
        * exp (-(((k : ℂ) + 2) / 2 * u)))
      = exp (-((1 / 2 + sigma * (lb + 1 / 2)) * (((k : ℂ) + 3) * (u + nub)))) := by
      simp only [← exp_add, hlb]; congr 1; ring
    rw [← this]; ring
  have hre : ∀ u : ℂ, (((k : ℂ) + 3) * (u + nub)).re = (k + 3) * (u.re + nub.re) := by
    intro u; simp
  have hexp : ∀ a b : ℕ → ℕ → ℂ, (∀ m j, m < j → a j m = 0) →
      (∀ j n, b j n = (((k : ℂ) + 3) ^ 2) ^ (j + n) * a j (j + n)) →
      (HasExpansion (1 / 2 + sigma * (lb + 1 / 2)) nub kb b f ↔
        HasExpansion (1 / 2 + sigma * (l + 1 / 2)) (2 * nu) (k + 2) a
          (T k nub (exp (-((1 / 2 + sigma * (lb + 1 / 2)) * (((k : ℂ) + 3) * nub)))) f)) := by
    intro a b h0 hab
    have hs : ∀ (u v : ℂ),
        HasSum (fun i : ℕ × ℕ => b i.1 i.2
          * (exp nub * exp ((kb : ℂ) * (((k : ℂ) + 3) * (u + nub)))) ^ i.2
          * exp (((k : ℂ) + 3) * (u + nub)) ^ i.1) v ↔
        HasSum (fun i : ℕ × ℕ => a i.1 i.2
          * (exp (2 * nu) * exp (((k + 2 : ℝ) : ℂ) * u)) ^ i.2 * exp u ^ i.1) v := by
      intro u v
      have hinj : Function.Injective (fun i : ℕ × ℕ => ((i.1, i.1 + i.2) : ℕ × ℕ)) := by
        rintro ⟨j, n⟩ ⟨j', n'⟩ h
        simp only [Prod.mk.injEq] at h ⊢
        omega
      rw [← hinj.hasSum_iff (f := fun i : ℕ × ℕ => a i.1 i.2
          * (exp (2 * nu) * exp (((k + 2 : ℝ) : ℂ) * u)) ^ i.2 * exp u ^ i.1)]
      · have : (fun i : ℕ × ℕ => b i.1 i.2
          * (exp nub * exp ((kb : ℂ) * (((k : ℂ) + 3) * (u + nub)))) ^ i.2
          * exp (((k : ℂ) + 3) * (u + nub)) ^ i.1)
          = (fun i : ℕ × ℕ => a i.1 i.2
          * (exp (2 * nu) * exp (((k + 2 : ℝ) : ℂ) * u)) ^ i.2 * exp u ^ i.1)
            ∘ (fun i : ℕ × ℕ => ((i.1, i.1 + i.2) : ℕ × ℕ)) := by
          funext ⟨j, n⟩
          simp only [Function.comp, hab]
          have x1 : exp (2 * nu) = ((k : ℂ) + 3) ^ 2 * exp (((k : ℂ) + 3) * nub) := by
            have : exp (2 * nu) = exp nu ^ 2 := by rw [← exp_nat_mul]; norm_num
            rw [this, expnu hk hnu, mul_pow, ← exp_nat_mul]
            congr 2; push_cast; ring
          have x2 : exp nub * exp ((kb : ℂ) * (((k : ℂ) + 3) * (u + nub)))
              = exp (((k : ℂ) + 3) * nub) * exp (((k + 2 : ℝ) : ℂ) * u) := by
            simp only [← exp_add]; congr 1
            rw [hkb]; push_cast; field_simp; ring
          have x3 : exp (((k : ℂ) + 3) * (u + nub))
              = exp (((k : ℂ) + 3) * nub) * exp (((k + 2 : ℝ) : ℂ) * u) * exp u := by
            simp only [← exp_add]; congr 1
            push_cast; ring
          rw [x1, x2, x3]
          simp only [mul_pow, pow_add]
          ring
        rw [this]
      · rintro ⟨j, m⟩ hm
        have : m < j := by
          by_contra hlt
          exact hm ⟨(j, m - j), by simp; omega⟩
        simp [h0 m j this]
    constructor
    · rintro ⟨rho, h⟩
      refine ⟨rho / (k + 3) - nub.re, fun u hu => ?_⟩
      rw [hval u, ← hs]
      refine h _ ?_
      rw [hre]
      have : u.re + nub.re < rho / (k + 3) := by linarith
      rw [lt_div_iff₀ h3r] at this
      linarith
    · rintro ⟨rho, h⟩
      refine ⟨(k + 3) * (rho + nub.re), fun w hw => ?_⟩
      obtain ⟨u, rfl⟩ := w_surj hk nub w
      rw [hs, ← hval u]
      refine h u ?_
      rw [hre] at hw
      have := lt_of_mul_lt_mul_left hw h3r.le
      linarith
  constructor
  · rintro ⟨b, hb, he⟩
    have h0 : ∀ m j, m < j →
        (fun j m => if j ≤ m then b j (m - j) / (((k : ℂ) + 3) ^ 2) ^ m else 0) j m = 0 := by
      intro m j h
      simp only
      rw [if_neg (by omega)]
    have hab : ∀ j n, b j n = (((k : ℂ) + 3) ^ 2) ^ (j + n)
        * (fun j m => if j ≤ m then b j (m - j) / (((k : ℂ) + 3) ^ 2) ^ m else 0) j (j + n) := by
      intro j n
      simp only
      rw [if_pos (by omega), Nat.add_sub_cancel_left]
      field_simp
    exact ⟨_, (rec_iff hk hkb hlb s z h0 hab).mpr hb, (hexp _ b h0 hab).mp he⟩
  · rintro ⟨a, ha, he⟩
    have h0 := a_zero hg s ha
    exact ⟨fun j n => (((k : ℂ) + 3) ^ 2) ^ (j + n) * a j (j + n),
      (rec_iff hk hkb hlb s z h0 (fun _ _ => rfl)).mp ha, (hexp a _ h0 (fun _ _ => rfl)).mpr he⟩

/-! Uniqueness -/

theorem recB_unique {k : ℝ} (hk : -2 < k) {l lb sigma : ℂ} {kb : ℝ} (hg : Gen k l sigma)
    (hkb : (kb : ℂ) = ((k : ℂ) + 2) / ((k : ℂ) + 3))
    (hlb : l + 1 / 2 = ((k : ℂ) + 3) * (lb + 1 / 2)) (z : Fin 0 → ℂ) {b c : ℕ → ℕ → ℂ}
    (hb : RecursionB kb lb sigma z b) (hc : RecursionB kb lb sigma z c) : b = c := by
  have key : ∀ N j n : ℕ, j + n = N → b j n = c j n := by
    intro N
    induction N with
    | zero =>
      intro j n h
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ n = 0 := by omega
      rw [hb.1, hc.1]
    | succ N ih =>
      intro j n h
      have h1 := hb.2 j n
      have h2 := hc.2 j n
      simp only [poleCoeff0, zero_mul, Finset.sum_const_zero, add_zero] at h1 h2
      have e1 : (if 1 ≤ j then b (j - 1) n else 0) = (if 1 ≤ j then c (j - 1) n else 0) := by
        split_ifs with hj
        · exact ih _ _ (by omega)
        · rfl
      have e2 : (if 1 ≤ n then b j (n - 1) else 0) = (if 1 ≤ n then c j (n - 1) else 0) := by
        split_ifs with hj
        · exact ih _ _ (by omega)
        · rfl
      rw [e1, e2, ← h2] at h1
      refine mul_left_cancel₀ ?_ h1
      have hh := hg j (j + n) (by simp; omega)
      rw [fac hk hkb hlb] at hh
      exact right_ne_zero_of_mul hh
  funext j n
  exact key _ j n rfl

theorem entire_of_sol {z : Fin 0 → ℂ} {V f : ℂ → ℂ} (h : IsSolution (regular z) V f) :
    Differentiable ℂ f := by
  have := h.1
  rw [reg0] at this
  exact differentiableOn_univ.mp this

theorem frob_unique {k : ℝ} (hk : -2 < k) {l lb nub sigma : ℂ} {kb : ℝ} (hg : Gen k l sigma)
    (hkb : (kb : ℂ) = ((k : ℂ) + 2) / ((k : ℂ) + 3))
    (hlb : l + 1 / 2 = ((k : ℂ) + 3) * (lb + 1 / 2)) (z : Fin 0 → ℂ) {f g : ℂ → ℂ}
    (h1 : IsFrobeniusB kb lb nub sigma z f) (h2 : IsFrobeniusB kb lb nub sigma z g) : f = g := by
  have hf := entire_of_sol h1.1
  have hg' := entire_of_sol h2.1
  obtain ⟨-, b, hb, r1, e1⟩ := h1
  obtain ⟨-, c, hc, r2, e2⟩ := h2
  obtain rfl := recB_unique hk hg hkb hlb z hb hc
  have hev : f =ᶠ[𝓝 (((min r1 r2 - 1 : ℝ)) : ℂ)] g := by
    have ho : IsOpen {u : ℂ | u.re < min r1 r2} := isOpen_lt continuous_re continuous_const
    filter_upwards [ho.mem_nhds (by simp only [Set.mem_setOf_eq, ofReal_re]; linarith)] with u hu
    have hu' : u.re < min r1 r2 := hu
    have := (e1 u (lt_of_lt_of_le hu' (min_le_left _ _))).unique
      (e2 u (lt_of_lt_of_le hu' (min_le_right _ _)))
    exact mul_left_cancel₀ (exp_ne_zero _) this
  have a1 : AnalyticOnNhd ℂ f Set.univ := fun x _ => hf.analyticAt x
  have a2 : AnalyticOnNhd ℂ g Set.univ := fun x _ => hg'.analyticAt x
  exact a1.eq_of_eventuallyEq a2 hev

theorem E1 : Tendsto (fun t : ℝ => exp (-((t : ℂ) / 2)) * t) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    ((tendsto_id (α := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h2 := ((continuous_ofReal.tendsto 0).comp h).const_mul (2 : ℂ)
  simp only [ofReal_zero, mul_zero] at h2
  refine h2.congr fun t => ?_
  simp only [Function.comp, id]
  push_cast; ring

theorem actionB_tendsto {kb : ℝ} (hkb : kb < 1) (nub : ℂ) :
    Tendsto (fun t : ℝ => exp (-((t : ℂ) / 2)) * actionB kb nub t) atTop (𝓝 2) := by
  have hsum : ∀ (S : Finset ℕ) (a : ℂ), (∀ j ∈ S, 1 ≤ j) →
      Tendsto (fun t : ℝ => 2 * (1 + ∑ j ∈ S,
        (sqrtCoeff j : ℂ) * (exp nub ^ j * exp (-(j : ℂ) * (1 - kb) * (t : ℂ))) / (1 - (j : ℂ) / a)))
        atTop (𝓝 2) := by
    intro S a hS
    have h : Tendsto (fun t : ℝ => ∑ j ∈ S,
        (sqrtCoeff j : ℂ) * (exp nub ^ j * exp (-(j : ℂ) * (1 - kb) * (t : ℂ))) / (1 - (j : ℂ) / a))
        atTop (𝓝 (∑ j ∈ S, 0)) := by
      refine tendsto_finset_sum _ fun j hj => ?_
      have hj1 : (0 : ℝ) < j := by exact_mod_cast hS j hj
      have hc : 0 < (j : ℝ) * (1 - kb) := mul_pos hj1 (by linarith)
      have := (((E0 hc).const_mul (exp nub ^ j)).const_mul (sqrtCoeff j : ℂ)).div_const
        (1 - (j : ℂ) / a)
      simp only [mul_zero, zero_div] at this
      refine this.congr fun t => ?_
      push_cast; ring_nf
    have := (h.const_add 1).const_mul (2 : ℂ)
    simpa using this
  have hc : ∀ t : ℝ, exp (-((t : ℂ) / 2)) * exp ((t : ℂ) / 2) = 1 := by
    intro t; rw [← exp_add]; simp
  unfold actionB
  simp only
  split_ifs with hif
  · have h1 := hsum (Finset.Ico 1 ⌊1 / (2 * (1 - kb))⌋₊) ((1 / (2 * (1 - kb)) : ℝ) : ℂ)
      (fun j hj => (Finset.mem_Ico.mp hj).1)
    have h0 : Tendsto (fun t : ℝ => exp (-((t : ℂ) / 2))) atTop (𝓝 0) := by
      refine (E0 (c := 1 / 2) (by norm_num)).congr fun t => ?_
      congr 1; push_cast; ring
    have h2 := (E1.sub (h0.mul_const (nub / (1 - kb)))).const_mul
      ((sqrtCoeff ⌊1 / (2 * (1 - kb))⌋₊ : ℂ) * exp nub ^ ⌊1 / (2 * (1 - kb))⌋₊)
    have h3 := h1.add h2
    simp only [zero_mul, sub_zero, mul_zero, add_zero] at h3
    refine h3.congr fun t => ?_
    linear_combination (-2 * (1 + ∑ j ∈ Finset.Ico 1 ⌊1 / (2 * (1 - kb))⌋₊,
        (sqrtCoeff j : ℂ) * (exp nub ^ j * exp (-(j : ℂ) * (1 - kb) * (t : ℂ)))
          / (1 - (j : ℂ) / ((1 / (2 * (1 - kb)) : ℝ) : ℂ)))) * hc t
  · have h1 := hsum (Finset.Icc 1 ⌊1 / (2 * (1 - kb))⌋₊) ((1 / (2 * (1 - kb)) : ℝ) : ℂ)
      (fun j hj => (Finset.mem_Icc.mp hj).1)
    refine h1.congr fun t => ?_
    linear_combination (-2 * (1 + ∑ j ∈ Finset.Icc 1 ⌊1 / (2 * (1 - kb))⌋₊,
        (sqrtCoeff j : ℂ) * (exp nub ^ j * exp (-(j : ℂ) * (1 - kb) * (t : ℂ)))
          / (1 - (j : ℂ) / ((1 / (2 * (1 - kb)) : ℝ) : ℂ)))) * hc t

theorem action_pos {kb : ℝ} (hkb : kb < 1) (nub : ℂ) :
    ∀ᶠ t : ℝ in atTop, 0 < (actionB kb nub t).re := by
  have h := (continuous_re.tendsto _).comp (actionB_tendsto hkb nub)
  have h2 : ∀ᶠ t : ℝ in atTop, 0 < (exp (-((t : ℂ) / 2)) * actionB kb nub t).re :=
    h.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [h2] with t ht
  have e : exp (-((t : ℂ) / 2)) = ((Real.exp (-(t / 2)) : ℝ) : ℂ) := by push_cast; rfl
  rw [e, re_ofReal_mul] at ht
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp ht

theorem wr_const {V f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h1 : ∀ u, dx (dx f) u = V u * f u) (h2 : ∀ u, dx (dx g) u = V u * g u) (u v : ℂ) :
    wr f g u = wr f g v := by
  have hd : ∀ u, HasDerivAt (wr f g) 0 u := by
    intro u
    have := ((hd_dx hf u).mul (hd_dx (diff_dx hg) u)).sub ((hd_dx (diff_dx hf) u).mul (hd_dx hg u))
    rw [h1, h2] at this
    have h' : HasDerivAt (wr f g) _ u := this
    convert h' using 1
    ring
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) u v

theorem sib_unique {kb : ℝ} (hkb : kb < 1) {lb nub : ℂ} {z : Fin 0 → ℂ} {f g : ℂ → ℂ}
    (h1 : IsSibuyaB kb lb nub z f) (h2 : IsSibuyaB kb lb nub z g) : f = g := by
  have hf := entire_of_sol h1.1
  have hg := entire_of_sol h2.1
  obtain ⟨⟨-, s1⟩, p1, q1⟩ := h1
  obtain ⟨⟨-, s2⟩, p2, q2⟩ := h2
  rw [reg0] at s1 s2
  have hc := wr_const hf hg (fun u => s1 u (Set.mem_univ _)) (fun u => s2 u (Set.mem_univ _))
  have hW : ∀ u, wr f g u = 0 := by
    have hlim := ((p1.mul q2).sub (q1.mul p2)).norm
    have e0 : ‖(1 : ℂ) * (-1) - (-1) * 1‖ = 0 := by norm_num
    rw [e0] at hlim
    have hle : ∀ᶠ t : ℝ in atTop, ‖wr f g 0‖ ≤
        ‖(exp (-((t : ℂ) / 4)) * exp (actionB kb nub t) * f t)
          * (exp ((t : ℂ) / 4) * exp (actionB kb nub t) * dx g t)
          - (exp ((t : ℂ) / 4) * exp (actionB kb nub t) * dx f t)
            * (exp (-((t : ℂ) / 4)) * exp (actionB kb nub t) * g t)‖ := by
      filter_upwards [action_pos hkb nub] with t ht
      have e : (exp (-((t : ℂ) / 4)) * exp (actionB kb nub t) * f t)
          * (exp ((t : ℂ) / 4) * exp (actionB kb nub t) * dx g t)
          - (exp ((t : ℂ) / 4) * exp (actionB kb nub t) * dx f t)
            * (exp (-((t : ℂ) / 4)) * exp (actionB kb nub t) * g t)
          = exp (actionB kb nub t) ^ 2 * wr f g 0 := by
        rw [hc 0 t]
        have : exp (-((t : ℂ) / 4)) * exp ((t : ℂ) / 4) = 1 := by rw [← exp_add]; simp
        unfold wr
        linear_combination (exp (actionB kb nub t) ^ 2 * (f t * dx g t - dx f t * g t)) * this
      have hn : 1 ≤ ‖exp (actionB kb nub t) ^ 2‖ := by
        rw [norm_pow, norm_exp]
        exact one_le_pow₀ (Real.one_le_exp ht.le)
      rw [e, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hn
    have h0 : ‖wr f g 0‖ ≤ 0 := ge_of_tendsto hlim hle
    intro u
    rw [hc u 0]
    exact norm_le_zero_iff.mp h0
  have hne : ∀ᶠ t : ℝ in atTop, g t ≠ 0 := by
    filter_upwards [p2.eventually_ne one_ne_zero] with t ht h
    exact ht (by rw [h, mul_zero])
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp hne
  have hdr : ∀ t : ℝ, T0 ≤ t → HasDerivAt (fun t : ℝ => f t / g t) 0 t := by
    intro t ht
    have := ((hd_dx hf t).div (hd_dx hg t) (hT0 t ht)).comp_ofReal
    have h' : HasDerivAt (fun t : ℝ => f t / g t) _ t := this
    convert h' using 1
    have hw := hW t
    unfold wr at hw
    rw [eq_comm, div_eq_zero_iff]
    left
    linear_combination -exp (t : ℂ) * hw
  have hconst : ∀ t : ℝ, T0 ≤ t → f t / g t = f T0 / g T0 := by
    intro t ht
    exact constant_of_has_deriv_right_zero (a := T0) (b := t) (f := fun t : ℝ => f t / g t)
      (fun x hx => (hdr x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hdr x hx.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have hl : Tendsto (fun t : ℝ => f t / g t) atTop (𝓝 1) := by
    have := p1.div p2 one_ne_zero
    rw [div_one] at this
    refine this.congr fun t => ?_
    have a1 := exp_ne_zero (-((t : ℂ) / 4))
    have a2 := exp_ne_zero (actionB kb nub t)
    exact mul_div_mul_left _ _ (mul_ne_zero a1 a2)
  have h1 : f T0 / g T0 = 1 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hl
    filter_upwards [eventually_ge_atTop T0] with t ht
    exact (hconst t ht).symm
  have heq : ∀ t : ℝ, T0 ≤ t → f t = g t := by
    intro t ht
    have := hconst t ht
    rw [h1] at this
    exact (div_eq_one_iff_eq (hT0 t ht)).mp this
  have a1 : AnalyticOnNhd ℂ f Set.univ := fun x _ => hf.analyticAt x
  have a2 : AnalyticOnNhd ℂ g Set.univ := fun x _ => hg.analyticAt x
  refine a1.eq_of_frequently_eq a2 (z₀ := (T0 : ℂ)) ?_
  have hm : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] T0) (𝓝[≠] (T0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto T0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : t ≠ T0 := ne_of_gt ht
    simpa using this
  refine hm.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact heq t (le_of_lt ht)

theorem const_id {k : ℝ} (hk : -2 < k) {l nu nub lb sigma : ℂ}
    (hl : -(1 / 2) < l.re)
    (hnu : nu = (Real.log (k + 3) : ℂ) + ((k : ℂ) + 3) / 2 * nub)
    (hlb : l + 1 / 2 = ((k : ℂ) + 3) * (lb + 1 / 2)) :
    (l + 1 / 2) ^ (-(1 / 2) : ℂ)
      * exp ((-(1 / 2) + sigma * (2 * l + 2 * ((0 : ℤ) : ℂ) + 1) / ((k : ℂ) + 3)) * nu)
      * (exp (-(((k : ℂ) + 3) / 4 * nub))
        * exp (-((1 / 2 + sigma * (lb + 1 / 2)) * (((k : ℂ) + 3) * nub)))
        * ((k : ℂ) + 3) * exp (((k : ℂ) + 3) * nub))
      = ((k + 3 : ℝ) : ℂ) ^ (sigma * (2 * lb + 1)) * (lb + 1 / 2) ^ (-(1 / 2) : ℂ) := by
  have h3 := k3 hk
  have h3r : 0 < k + 3 := by linarith
  have hl0 : l + 1 / 2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
    linarith
  have hlb0 : lb + 1 / 2 ≠ 0 := by
    intro h; rw [h, mul_zero] at hlb; exact hl0 hlb
  have hc : ((k : ℂ) + 3) = ((k + 3 : ℝ) : ℂ) := by push_cast; rfl
  have hc0 : ((k + 3 : ℝ) : ℂ) ≠ 0 := by rw [← hc]; exact h3
  have hlog : Complex.log (l + 1 / 2) = (Real.log (k + 3) : ℂ) + Complex.log (lb + 1 / 2) := by
    rw [hlb, hc, log_ofReal_mul h3r hlb0]
  have hk' : ((k : ℂ) + 3) = exp (Real.log (k + 3) : ℂ) := by
    rw [← ofReal_exp, Real.exp_log h3r, hc]
  have he : sigma * (2 * l + 2 * ((0 : ℤ) : ℂ) + 1) / ((k : ℂ) + 3) = sigma * (2 * lb + 1) := by
    have : 2 * l + 2 * ((0 : ℤ) : ℂ) + 1 = ((k : ℂ) + 3) * (2 * lb + 1) := by
      push_cast; linear_combination 2 * hlb
    rw [this]; field_simp
  rw [he, cpow_def_of_ne_zero hl0, cpow_def_of_ne_zero hlb0, cpow_def_of_ne_zero hc0, hlog,
    ← ofReal_log h3r.le, hnu]
  have hmid : exp (-(((k : ℂ) + 3) / 4 * nub))
        * exp (-((1 / 2 + sigma * (lb + 1 / 2)) * (((k : ℂ) + 3) * nub)))
        * ((k : ℂ) + 3) * exp (((k : ℂ) + 3) * nub)
      = exp (-(((k : ℂ) + 3) / 4 * nub))
        * exp (-((1 / 2 + sigma * (lb + 1 / 2)) * (((k : ℂ) + 3) * nub)))
        * exp (Real.log (k + 3) : ℂ) * exp (((k : ℂ) + 3) * nub) := by
    rw [← hk']
  rw [hmid]
  simp only [← exp_add]
  congr 1
  ring

theorem Q_iff {k : ℝ} (hk : -2 < k) {l nub lb sigma N : ℂ} {kb : ℝ}
    (hl : -(1 / 2) < l.re) (hg : Gen k l sigma)
    (hN : N = ((2 / (k + 3) * Real.log (k + 3) : ℝ) : ℂ) + nub)
    (hkb : kb = (k + 2) / (k + 3))
    (hlb : l + 1 / 2 = ((k : ℂ) + 3) * (lb + 1 / 2)) (s z : Fin 0 → ℂ) (q : ℂ) :
    IsQB kb lb z sigma nub q ↔
      IsQG k l 0 s sigma N (((k + 3 : ℝ) : ℂ) ^ (sigma * (2 * lb + 1)) * q) := by
  have h3 := k3 hk
  have h3r : 0 < k + 3 := by linarith
  have hkbc : (kb : ℂ) = ((k : ℂ) + 2) / ((k : ℂ) + 3) := by rw [hkb]; push_cast; rfl
  have hnu : ((k : ℂ) + 3) / 2 * N = (Real.log (k + 3) : ℂ) + ((k : ℂ) + 3) / 2 * nub := by
    rw [hN]; push_cast; field_simp
  have hcc := const_id (sigma := sigma) hk hl hnu hlb
  have hp0 : ((k + 3 : ℝ) : ℂ) ^ (sigma * (2 * lb + 1)) ≠ 0 := by
    have : ((k + 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3r.ne'
    rw [cpow_def_of_ne_zero this]; exact exp_ne_zero _
  have hwr : ∀ {f g : ℂ → ℂ}, Differentiable ℂ f → Differentiable ℂ g → ∀ u : ℂ,
      1 / 2 * exp (-(Real.pi * I / 4)) * (l + 1 / 2) ^ (-(1 / 2) : ℂ)
      * exp ((-(1 / 2) + sigma * (2 * l + 2 * ((0 : ℤ) : ℂ) + 1) / ((k : ℂ) + 3))
        * (((k : ℂ) + 3) / 2 * N))
      * wr (T k nub (exp (-(((k : ℂ) + 3) / 4 * nub))) f)
        (T k nub (exp (-((1 / 2 + sigma * (lb + 1 / 2)) * (((k : ℂ) + 3) * nub)))) g) u
      = ((k + 3 : ℝ) : ℂ) ^ (sigma * (2 * lb + 1)) *
        (1 / 2 * exp (-(Real.pi * I / 4)) * (lb + 1 / 2) ^ (-(1 / 2) : ℂ)
          * wr f g (((k : ℂ) + 3) * (u + nub))) := by
    intro f g hf hg u
    rw [wrT k nub _ _ hf hg]
    linear_combination (1 / 2 * exp (-(Real.pi * I / 4))
      * wr f g (((k : ℂ) + 3) * (u + nub))) * hcc
  constructor
  · rintro ⟨f, g, hf, hg1, hq⟩
    have df := entire_of_sol hf.1
    have dg := entire_of_sol hg1.1
    refine ⟨_, _, (sibT hk hnu hkb hlb s z df).mp hf, (frobT hk hg hnu hkbc hlb s z dg).mp hg1, ?_⟩
    intro u _
    rw [hwr df dg u, ← hq _ (by rw [reg0]; exact Set.mem_univ _)]
  · rintro ⟨F, G, hF, hG, hq⟩
    obtain ⟨f, rfl, df⟩ := T_surj hk nub (exp_ne_zero (-(((k : ℂ) + 3) / 4 * nub))) F
    obtain ⟨g, rfl, dg⟩ := T_surj hk nub
      (exp_ne_zero (-((1 / 2 + sigma * (lb + 1 / 2)) * (((k : ℂ) + 3) * nub)))) G
    replace df := df (entire_of_sol hF.1)
    replace dg := dg (entire_of_sol hG.1)
    refine ⟨f, g, (sibT hk hnu hkb hlb s z df).mpr hF, (frobT hk hg hnu hkbc hlb s z dg).mpr hG, ?_⟩
    intro w _
    obtain ⟨u, rfl⟩ := w_surj hk nub w
    have := hq u (by rw [reg0]; exact Set.mem_univ _)
    rw [hwr df dg u] at this
    exact mul_left_cancel₀ hp0 this

theorem QB_unique {k : ℝ} (hk : -2 < k) {l nub lb sigma : ℂ} {kb : ℝ}
    (hg : Gen k l sigma) (hkb : kb = (k + 2) / (k + 3))
    (hlb : l + 1 / 2 = ((k : ℂ) + 3) * (lb + 1 / 2)) (z : Fin 0 → ℂ) {q q' : ℂ}
    (h : IsQB kb lb z sigma nub q) (h' : IsQB kb lb z sigma nub q') : q = q' := by
  have hkbc : (kb : ℂ) = ((k : ℂ) + 2) / ((k : ℂ) + 3) := by rw [hkb]; push_cast; rfl
  have hlt : kb < 1 := by rw [hkb, div_lt_one (by linarith)]; linarith
  obtain ⟨f, g, hf, hg1, hq⟩ := h
  obtain ⟨f', g', hf', hg1', hq'⟩ := h'
  obtain rfl := sib_unique hlt hf hf'
  obtain rfl := frob_unique hk hg hkbc hlb z hg1 hg1'
  have m : (0 : ℂ) ∈ regular z := by rw [reg0]; exact Set.mem_univ _
  rw [hq 0 m, hq' 0 m]

end OMA.P_arxiv_2312_08842_c2

open OMA.P_arxiv_2312_08842_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_08842_c2.main := by
  intro k l hk hl kb lb hkb hlb sigma hs s z nub N
  have h3 := k3 hk
  have hlb' : l + 1 / 2 = ((k : ℂ) + 3) * (lb + 1 / 2) := by rw [hlb]; field_simp
  have hg := gen_of hk hl hs
  have hiff := fun q => Q_iff (sigma := sigma) (nub := nub) (N := N) hk hl hg rfl hkb hlb' s z q
  have huB : ∀ q q' : ℂ, IsQB kb lb z sigma nub q → IsQB kb lb z sigma nub q' → q = q' :=
    fun q q' h h' => QB_unique hk hg hkb hlb' z h h'
  refine ⟨?_, huB, hiff⟩
  intro q q' h h'
  have hp0 : ((k + 3 : ℝ) : ℂ) ^ (sigma * (2 * lb + 1)) ≠ 0 := by
    have : ((k + 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : k + 3 ≠ 0)
    rw [Complex.cpow_def_of_ne_zero this]; exact Complex.exp_ne_zero _
  have e : ∀ q : ℂ, q = ((k + 3 : ℝ) : ℂ) ^ (sigma * (2 * lb + 1))
      * ((((k + 3 : ℝ) : ℂ) ^ (sigma * (2 * lb + 1)))⁻¹ * q) := by
    intro q; field_simp
  rw [e q] at h
  rw [e q'] at h'
  have := huB _ _ ((hiff _).mpr h) ((hiff _).mpr h')
  exact mul_left_cancel₀ (inv_ne_zero hp0) this
