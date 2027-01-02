import OMAStatements.S_mo_510146_c2

open Complex
open scoped ContDiff ComplexConjugate Topology Manifold

namespace OMA.S_mo_510146_c2
noncomputable section

private lemma phase_unit (x : ℝ) : normSq (Complex.exp ((x : ℂ) * I)) = 1 := by
  rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]

private lemma sphere (θ φ ψ : ℝ) :
    normSq (euler θ φ ψ).1 + normSq (euler θ φ ψ).2 = 1 := by
  simp only [euler, turn, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, normSq_mul,
    ← ofReal_neg, phase_unit, normSq_ofReal, one_mul, mul_one, ← sq]
  exact Real.cos_sq_add_sin_sq _

private lemma shift (θ φ ψ s : ℝ) :
    euler θ φ (ψ + s) = Complex.exp (((s / 2 : ℝ) : ℂ) * I) • euler θ φ ψ := by
  unfold euler turn
  rw [add_div, ofReal_add, add_mul, Complex.exp_add, mul_comm, mul_smul]

private lemma angles (θ φ ψ : ℝ) :
    euler θ φ (ψ + 2 * Real.pi) = -euler θ φ ψ ∧
    ∀ s : ℝ, euler θ φ (ψ+s) = euler θ φ ψ ↔ ∃ k : ℤ, s = k * (4 * Real.pi) := by
  have he : euler θ φ ψ ≠ 0 := by
    have h := sphere θ φ ψ
    intro h0
    simp [h0] at h
  constructor
  · rw [shift, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), exp_pi_mul_I, neg_one_smul]
  intro s
  have can (z : ℂ) : z • euler θ φ ψ = euler θ φ ψ ↔ z = 1 := by
    rw [← sub_eq_zero, ← sub_eq_zero (a := z)]
    have ee : z • euler θ φ ψ - euler θ φ ψ = (z-1) • euler θ φ ψ := by
      rw [sub_smul, one_smul]
    rw [ee, smul_eq_zero, or_iff_left he]
  rw [shift, can,
    ← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro k
  constructor
  · intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith
  · intro h
    rw [h]
    push_cast
    ring

private lemma tangent (m : ℕ) (p v : U) (hp : p.1 ≠ 0) :
    HasDerivAt (fun t : ℂ => changeChart m (p + t • v)) (tangentChange m p v) 0 := by
  have lin (x y : ℂ) : HasDerivAt (fun t : ℂ => x + t*y) y 0 := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const y).const_add x)
  have h := lin p.1 v.1
  have hi := h.inv (by simpa using hp)
  have hm := (h.pow m).mul (lin p.2 v.2)
  have e : (m : ℂ) * p.1 ^ (m-1) * v.1 * p.2 + p.1 ^ m * v.2 =
      p.1 ^ m * (v.2 + m * p.2 * (v.1 / p.1)) := by
    cases m with
    | zero => simp
    | succ l =>
      rw [Nat.succ_sub_one, pow_succ]
      field_simp
      ring
  simpa only [changeChart, tangentChange, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Pi.inv_apply, Pi.mul_apply, Pi.pow_apply, zero_mul, add_zero, e]
    using hi.prodMk hm

private lemma charts (m : ℕ) (p : U) (hp : p.1 ≠ 0) :
    changeChart m (changeChart m p) = p ∧ ContDiffAt ℂ ∞ (changeChart m) p ∧
    (∀ v : U, HasDerivAt (fun t : ℂ => changeChart m (p + t • v)) (tangentChange m p v) 0) ∧
    (p.2 ≠ 0 → changeChart m (chartMap m p) = chartMap m p.swap) := by
  refine ⟨?_, ?_, fun v => tangent m p v hp, ?_⟩
  · simp [changeChart, inv_pow, hp]
  · unfold changeChart
    fun_prop (disch := exact hp)
  · intro hq
    simp [chartMap, changeChart, div_pow, hp]

private lemma quotient (p q : U) (hp : p.1 ≠ 0) (hq : q.1 ≠ 0) :
    (chartMap 1 p = chartMap 1 q ↔ p = q) ∧
    (chartMap 2 p = chartMap 2 q ↔ p = q ∨ p = -q) := by
  have pos (hr : p.2 / p.1 = q.2 / q.1) (ha : p.1 = q.1) : p = q := by
    rw [ha] at hr
    exact Prod.ext ha ((div_left_inj' hq).mp hr)
  simp only [chartMap, Prod.mk.injEq, pow_one, sq_eq_sq_iff_eq_or_eq_neg]
  refine ⟨⟨fun h => pos h.1 h.2, by rintro rfl; exact ⟨rfl, rfl⟩⟩, ?_⟩
  constructor
  · rintro ⟨hr, ha | ha⟩
    · exact Or.inl (pos hr ha)
    · right
      rw [ha, div_neg, neg_eq_iff_eq_neg, ← neg_div] at hr
      exact Prod.ext ha ((div_left_inj' hq).mp hr)
  · rintro (rfl | rfl) <;> simp

private lemma apos (x : ℂ) : 0 < A x := by
  unfold A
  exact add_pos_of_pos_of_nonneg one_pos (normSq_nonneg _)

private lemma wnonneg (m : ℕ) (p : U) : 0 ≤ W m p :=
  mul_nonneg (pow_nonneg (apos _).le _) (normSq_nonneg _)

private lemma wpos (m : ℕ) (p : U) (h : p.2 ≠ 0) : 0 < W m p :=
  mul_pos (pow_pos (apos _) _) (normSq_pos.mpr h)

private lemma normSmooth : ContDiff ℝ ∞ (fun z : ℂ => normSq z) := by
  simp only [normSq_apply]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

private lemma smoothA : ContDiff ℝ ∞ A := by
  exact contDiff_const.add normSmooth

private lemma smoothW (m : ℕ) : ContDiff ℝ ∞ (W m) :=
  ((smoothA.comp contDiff_fst).pow m).mul (normSmooth.comp contDiff_snd)

private lemma smoothD (m : ℕ) :
    ContDiff ℝ ∞ (fun y : U × U => covD m y.1 y.2) := by
  have f : ContDiff ℝ ∞ (fun y : U × U => y.1.1) := contDiff_fst.comp contDiff_fst
  have g : ContDiff ℝ ∞ (fun y : U × U => y.1.2) := contDiff_snd.comp contDiff_fst
  have h : ContDiff ℝ ∞ (fun y : U × U => y.2.1) := contDiff_fst.comp contDiff_snd
  have k : ContDiff ℝ ∞ (fun y : U × U => y.2.2) := contDiff_snd.comp contDiff_snd
  simp only [covD, div_eq_mul_inv, ← ofReal_inv]
  exact k.add ((contDiff_const.mul g).mul (((Complex.conjCLE.contDiff.comp f).mul h).mul
    (Complex.ofRealCLM.contDiff.comp ((smoothA.comp f).inv (fun y => (apos _).ne')))))

private lemma normalPlane (n m : ℕ) (hm : 0 < m) (a t du dψ : ℝ) (ht : t ≠ 0) :
    punctured n m a (0, t) (0, (du : ℂ) + I * ↑(t * m * dψ / 2)) =
      radial n a (t^2) * du^2 + t^2 * ((t^2 + n * a^2) / (t^2 + a^2)) * (dψ / 2)^2 := by
  have hr : 0 < t^2 + a^2 := by positivity
  simp [punctured, W, A, J, covD, normSq_ofReal, ← sq, angular]
  field_simp

private lemma verticalReal (n m : ℕ) (a t : ℝ) (ht : t ≠ 0) :
    punctured n m a (0, t) (0, 1) = radial n a (t^2) := by
  simp [punctured, W, A, J, covD, normSq_ofReal, ← sq, ht]

private lemma verticalImag (n m : ℕ) (a t : ℝ) (ht : t ≠ 0) :
    punctured n m a (0, (t : ℂ) * I) (0, 1) = angular n m a (t^2) := by
  simp [punctured, W, A, J, covD, normSq_ofReal, normSq_mul, ← sq, ht]

private lemma forced (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (a : ℝ) (ha : 0 < a)
    (h : Fills n m a) : m = n := by
  obtain ⟨g, _, hg, _, _, he⟩ := h
  have hg' := hg.1.continuous
  have h₁ : (fun t : ℝ => g (0, ↑t) (0, 1)) = fun t => radial n a (t^2) := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℝ))
    · exact hg'.comp (show Continuous (fun t : ℝ => ((0, (t : ℂ)), (0, 1)) : ℝ → U × U)
        from by fun_prop)
    · unfold radial
      fun_prop (disch := intros; positivity)
    · intro t ht
      change t ≠ 0 at ht
      exact (he (0, t) (0, 1) (ofReal_ne_zero.mpr ht)).1.trans (verticalReal n m a t ht)
  have h₂ : (fun t : ℝ => g (0, (t : ℂ) * I) (0, 1)) = fun t => angular n m a (t^2) := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℝ))
    · exact hg'.comp (show Continuous (fun t : ℝ => ((0, (t : ℂ) * I), (0, 1)) : ℝ → U × U)
        from by fun_prop)
    · unfold angular
      fun_prop (disch := intros; positivity)
    · intro t ht
      change t ≠ 0 at ht
      exact (he (0, (t : ℂ) * I) (0, 1) (mul_ne_zero (ofReal_ne_zero.mpr ht) I_ne_zero)).1.trans
        (verticalImag n m a t ht)
  have e : radial n a 0 = angular n m a 0 := by
    simpa using (congrFun h₁ 0).symm.trans (by simpa using congrFun h₂ 0 :
      g (0, ((0:ℝ) : ℂ)) (0,1) = angular n m a ((0:ℝ)^2))
  simp only [radial, angular, zero_add] at e
  field_simp at e
  have e' : (m:ℝ) = (n:ℝ) := by nlinarith
  exact_mod_cast e'

/- 径向和角向系数之差恰含因子 W，消去后得到跨零截面的公式。 -/
private def correction (n : ℕ) (a w : ℝ) : ℝ :=
  ((n : ℝ) - 1) * (n * (w + a^2) + (w + n * a^2)) /
    ((w + n * a^2) * (w + a^2) * (n : ℝ)^2)

private def regular (n : ℕ) (a : ℝ) (p v : U) : ℝ :=
  (W n p + a^2) * normSq v.1 / A p.1 ^ 2 +
  (angular n n a (W n p) * A p.1 ^ n * normSq (covD n p v) +
   correction n a (W n p) * (J n p v).re ^ 2)

private lemma coeff (n : ℕ) (hn : 0 < n) (a w : ℝ) (ha : 0 < a) (hw : 0 ≤ w) :
    radial n a w = angular n n a w + w * correction n a w := by
  unfold radial angular correction
  field_simp
  ring

private lemma jnorm (n : ℕ) (p v : U) :
    (J n p v).re ^ 2 + (J n p v).im ^ 2 = W n p * (A p.1 ^ n * normSq (covD n p v)) := by
  rw [sq, sq, ← normSq_apply]
  simp only [J, W, normSq_mul, normSq_ofReal, normSq_conj]
  ring

private lemma agree (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a)
    (p v : U) (hz : p.2 ≠ 0) : regular n a p v = punctured n n a p v := by
  unfold regular punctured
  rw [coeff n hn a _ ha (wnonneg n p)]
  congr 1
  rw [eq_div_iff (wpos n p hz).ne']
  linear_combination -angular n n a (W n p) * jnorm n p v

private lemma smoothJ (n : ℕ) :
    ContDiff ℝ ∞ (fun y : U × U => (J n y.1 y.2).re) := by
  have f : ContDiff ℝ ∞ (fun y : U × U => y.1.1) := contDiff_fst.comp contDiff_fst
  have g : ContDiff ℝ ∞ (fun y : U × U => y.1.2) := contDiff_snd.comp contDiff_fst
  exact Complex.reCLM.contDiff.comp (((Complex.ofRealCLM.contDiff.comp
    ((smoothA.comp f).pow n)).mul (Complex.conjCLE.contDiff.comp g)).mul (smoothD n))

private lemma smoothRegular (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ∞ (fun y : U × U => regular n a y.1 y.2) := by
  have f : ContDiff ℝ ∞ (fun y : U × U => A y.1.1) :=
    smoothA.comp (contDiff_fst.comp contDiff_fst)
  have g : ContDiff ℝ ∞ (fun y : U × U => normSq y.2.1) :=
    normSmooth.comp (contDiff_fst.comp contDiff_snd)
  have w : ContDiff ℝ ∞ (fun y : U × U => W n y.1) := (smoothW n).comp contDiff_fst
  have r : ContDiff ℝ ∞ (fun y : U × U => W n y.1 + a^2) := w.add contDiff_const
  have s : ContDiff ℝ ∞ (fun y : U × U => W n y.1 + n * a^2) := w.add contDiff_const
  have h₁ : ContDiff ℝ ∞ (fun y : U × U => angular n n a (W n y.1)) := by
    refine s.div (r.mul contDiff_const) ?_
    intro y
    have hw := wnonneg n y.1
    change (W n y.1 + a^2) * (n : ℝ)^2 ≠ 0
    positivity
  have h₂ : ContDiff ℝ ∞ (fun y : U × U => correction n a (W n y.1)) := by
    refine (contDiff_const.mul ((contDiff_const.mul r).add s)).div
      ((s.mul r).mul contDiff_const) ?_
    intro y
    have hw := wnonneg n y.1
    change (W n y.1 + n * a^2) * (W n y.1 + a^2) * (n : ℝ)^2 ≠ 0
    positivity
  exact ((r.mul g).div (f.pow 2) (fun y => pow_ne_zero _ (apos _).ne')).add
    (((h₁.mul (f.pow n)).mul (normSmooth.comp (smoothD n))).add
      (h₂.mul ((smoothJ n).pow 2)))

private lemma positiveRegular (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a)
    (p v : U) (hv : v ≠ 0) : 0 < regular n a p v := by
  have hA := apos p.1
  have hw := wnonneg n p
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hang : 0 < angular n n a (W n p) := by
    unfold angular
    positivity
  have hcorr : 0 ≤ correction n a (W n p) := by
    have hc := sub_nonneg.mpr hn'
    unfold correction
    positivity
  unfold regular
  by_cases h : v.1 = 0
  · have h₂ : v.2 ≠ 0 := fun e => hv (Prod.ext h e)
    have hd : 0 < normSq (covD n p v) := normSq_pos.mpr (by simpa [covD, h] using h₂)
    have h₁ := normSq_nonneg v.1
    positivity
  · have h₁ := normSq_pos.mpr h
    have h₂ := normSq_nonneg (covD n p v)
    positivity

private lemma hom (n : ℕ) (a : ℝ) (p v : U) (s : ℝ) :
    regular n a p (s • v) = s^2 * regular n a p v := by
  have hd : covD n p (s • v) = (s:ℂ) * covD n p v := by
    simp only [covD, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
    ring
  have hj : J n p (s • v) = (s:ℂ) * J n p v := by
    unfold J
    rw [hd]
    ring
  simp only [regular, hd, hj, Prod.smul_fst, Complex.real_smul, normSq_mul,
    normSq_ofReal, mul_re, ofReal_re, ofReal_im]
  ring

private lemma parallelogram (n : ℕ) (a : ℝ) (p v u : U) :
    regular n a p (v + u) + regular n a p (v - u) = 2 * (regular n a p v + regular n a p u) := by
  have hp : covD n p (v + u) = covD n p v + covD n p u := by
    simp only [covD, Prod.fst_add, Prod.snd_add]
    ring
  have hm : covD n p (v - u) = covD n p v - covD n p u := by
    simp only [covD, Prod.fst_sub, Prod.snd_sub]
    ring
  have jp : J n p (v + u) = J n p v + J n p u := by simp only [J, hp, mul_add]
  have jm : J n p (v - u) = J n p v - J n p u := by simp only [J, hm, mul_sub]
  simp only [regular, hp, hm, jp, jm, Prod.fst_add, Prod.fst_sub, normSq_apply, add_re,
    sub_re, add_im, sub_im]
  ring

/- 交叠区的变换律。 -/
private lemma Ainv (x : ℂ) (hx : x ≠ 0) : A x⁻¹ = A x / normSq x := by
  have h := (normSq_pos.mpr hx).ne'
  unfold A
  rw [normSq_inv]
  field_simp
  ring

private lemma power_cancel (n : ℕ) (x : ℂ) (hx : x ≠ 0) :
    A x⁻¹ ^ n * normSq (x^n) = A x ^ n := by
  rw [Ainv x hx, map_pow, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (normSq_pos.mpr hx).ne')]

private lemma wchange (n : ℕ) (p : U) (hp : p.1 ≠ 0) :
    W n (changeChart n p) = W n p := by
  simp only [W, changeChart, normSq_mul, ← mul_assoc, power_cancel n p.1 hp]

private lemma conn (x b : ℂ) (hx : x ≠ 0) :
    conj x⁻¹ * (-b / x^2) / (A x⁻¹ : ℂ) = conj x * b / (A x : ℂ) - b / x := by
  have hc : conj x ≠ 0 := by simpa using hx
  have he : (A x : ℂ) = 1 + x * conj x := by rw [mul_conj, A, ofReal_add, ofReal_one]
  have hA : (A x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (apos x).ne'
  rw [Ainv x hx, ofReal_div, ← mul_conj, map_inv₀]
  field_simp [hA]
  rw [he]
  ring

private lemma dchange (n : ℕ) (p v : U) (hp : p.1 ≠ 0) :
    covD n (changeChart n p) (tangentChange n p v) = p.1 ^ n * covD n p v := by
  simp only [covD, changeChart, tangentChange, conn p.1 v.1 hp]
  ring

private lemma jchange (n : ℕ) (p v : U) (hp : p.1 ≠ 0) :
    J n (changeChart n p) (tangentChange n p v) = J n p v := by
  unfold J
  rw [dchange n p v hp]
  simp only [changeChart, map_mul]
  calc
    _ = ↑(A p.1⁻¹ ^ n * normSq (p.1 ^ n)) * conj p.2 * covD n p v := by
      rw [ofReal_mul, ← mul_conj]
      ring
    _ = _ := by rw [power_cancel n p.1 hp]

private lemma compatible (n : ℕ) (a : ℝ) (p v : U) (hp : p.1 ≠ 0) :
    regular n a (changeChart n p) (tangentChange n p v) = regular n a p v := by
  unfold regular
  rw [wchange n p hp, jchange n p v hp, dchange n p v hp]
  simp only [changeChart, tangentChange, normSq_mul]
  have hc := power_cancel n p.1 hp
  have hn := normSq_pos.mpr hp
  have ha := apos p.1
  congr 1
  · rw [Ainv p.1 hp, normSq_div, normSq_neg, map_pow]
    field_simp
  · rw [← mul_assoc, mul_assoc (angular _ _ _ _) _ (normSq _), hc]

private lemma fillsSelf (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) :
    Fills n n a := by
  have hg : MetricChart (regular n a) :=
    ⟨smoothRegular n hn a ha, positiveRegular n hn a ha, hom n a, parallelogram n a⟩
  exact ⟨regular n a, regular n a, hg, hg, compatible n a,
    fun p v hz => ⟨agree n hn a ha p v hz, agree n hn a ha p v hz⟩⟩


/- 两张全纤维坐标图构成总空间的图册。 -/
private def north : PartialEquiv Total U where
  toFun p := (p.1.getD 0, p.2)
  invFun p := (some p.1, p.2)
  source := {p | p.1 ≠ none}
  target := Set.univ
  map_source' := by simp
  map_target' := by simp
  left_inv' := by rintro ⟨_ | x, z⟩ h <;> simp_all
  right_inv' := by simp

private def south (m : ℕ) : PartialEquiv Total U where
  toFun p := match p.1 with
    | none => (0, p.2)
    | some x => changeChart m (x, p.2)
  invFun := southParam m
  source := {p | p.1 ≠ some 0}
  target := Set.univ
  map_source' := by simp
  map_target' := by
    intro p _
    by_cases h : p.1 = 0 <;> simp [southParam, h]
  left_inv' := by
    rintro ⟨_ | x, z⟩ h
    · simp [southParam]
    · have hx : x ≠ 0 := by simpa using h
      simp [southParam, changeChart, hx]
  right_inv' := by
    rintro ⟨x,z⟩ _
    by_cases hx : x = 0
    · simp [southParam, hx]
    · simp [southParam, changeChart, hx]

private def cards (m : ℕ) : Set (PartialEquiv Total U) := {north, south m}

private lemma selfChart (e : PartialEquiv Total U) (h : e.target = Set.univ) :
    IsOpen (e.symm.trans e).source ∧ ContDiffOn ℂ ∞ (e.symm.trans e) (e.symm.trans e).source := by
  have he : (e.symm.trans e).source = Set.univ := by
    ext p
    have hp : p ∈ e.target := by rw [h]; trivial
    exact iff_of_true ⟨hp, e.map_target hp⟩ (Set.mem_univ _)
  rw [he]
  exact ⟨isOpen_univ, contDiffOn_id.congr (fun p _ => e.right_inv (by rw [h]; trivial))⟩

private lemma overlap (m : ℕ) (e f : PartialEquiv Total U) (he : e ∈ cards m)
    (hf : f ∈ cards m) : IsOpen (e.symm.trans f).source ∧
      ContDiffOn ℂ ∞ (e.symm.trans f) (e.symm.trans f).source := by
  have ho : IsOpen {p : U | p.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have hd : ContDiffOn ℂ ∞ (changeChart m) {p : U | p.1 ≠ 0} :=
    fun p hp => (charts m p hp).2.1.contDiffWithinAt
  rcases (show e = north ∨ e = south m from he) with rfl | rfl <;>
    rcases (show f = north ∨ f = south m from hf) with rfl | rfl
  · exact selfChart _ rfl
  · have hs : (north.symm.trans (south m)).source = {p : U | p.1 ≠ 0} := by
      ext p
      simp [PartialEquiv.trans_source, north, south]
    rw [hs]
    exact ⟨ho, hd⟩
  · have hs : ((south m).symm.trans north).source = {p : U | p.1 ≠ 0} := by
      ext p
      by_cases hp : p.1 = 0 <;> simp [PartialEquiv.trans_source, north, south, southParam, hp]
    rw [hs]
    refine ⟨ho, hd.congr ?_⟩
    intro p hp
    change p.1 ≠ 0 at hp
    change ((southParam m p).1.getD 0, (southParam m p).2) = changeChart m p
    simp [southParam, hp, changeChart]
  · exact selfChart _ rfl

private def core (m : ℕ) : ChartedSpaceCore U Total where
  atlas := cards m
  chartAt p := if p.1 = none then south m else north
  mem_chart_source := by
    rintro ⟨_ | x, z⟩ <;> simp [north, south]
  chart_mem_atlas := by
    intro p
    split <;> simp [cards]
  open_source e f he hf := (overlap m e f he hf).1
  continuousOn_toFun e f he hf := (overlap m e f he hf).2.continuousOn

private lemma manifolds (m : ℕ) :
    letI := (core m).toTopologicalSpace
    letI := (core m).toChartedSpace
    IsManifold 𝓘(ℂ, U) ∞ Total ∧ IsManifold 𝓘(ℝ, U) ∞ Total := by
  let := (core m).toTopologicalSpace
  let := (core m).toChartedSpace
  have h (e f : OpenPartialHomeomorph Total U) (he : e ∈ atlas U Total) (hf : f ∈ atlas U Total) :
      ContDiffOn ℂ ∞ (e.symm.trans f) (e.symm.trans f).source := by
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp he
    obtain ⟨ha', rfl⟩ := Set.mem_iUnion.mp ha
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hf
    obtain ⟨hb', rfl⟩ := Set.mem_iUnion.mp hb
    exact (overlap m a b ha' hb').2
  constructor
  · apply isManifold_of_contDiffOn
    intro e f he hf
    exact (h e f he hf).mono (fun _ hx => hx.1)
  · apply isManifold_of_contDiffOn
    intro e f he hf
    exact ((h e f he hf).restrict_scalars ℝ).mono (fun _ hx => hx.1)


private lemma separate {X : Type} [TopologicalSpace X] (e : OpenPartialHomeomorph X U)
    {p q : X} (hp : p ∈ e.source) (hq : q ∈ e.source) (hne : p ≠ q) :
    Disjoint (𝓝 p) (𝓝 q) :=
  (e.continuousAt hp).tendsto.disjoint
    (disjoint_nhds_nhds.mpr (fun h => hne (e.injOn hp hq h))) (e.continuousAt hq).tendsto

private lemma hausdorff (m : ℕ) :
    letI := (core m).toTopologicalSpace
    T2Space Total := by
  let := (core m).toTopologicalSpace
  let e := (core m).openPartialHomeomorph north (by change north ∈ cards m; simp [cards])
  let f := (core m).openPartialHomeomorph (south m) (by change south m ∈ cards m; simp [cards])
  have poles (z w : ℂ) : Disjoint (𝓝 ((some 0,z) : Total)) (𝓝 ((none,w) : Total)) := by
    let p : Total := (some 0,z)
    let q : Total := (none,w)
    have hp : p ∈ e.source := by change some (0 : ℂ) ≠ none; simp
    have hq : q ∈ f.source := by change none ≠ some (0 : ℂ); simp
    let l := 𝓝 p ⊓ 𝓝 q
    rw [disjoint_iff]
    by_contra hn
    have : l.NeBot := ⟨hn⟩
    have he : Filter.Tendsto (fun x => (e x).1) l (𝓝 0) :=
      (e.continuousAt hp).fst.tendsto.mono_left inf_le_left
    have hf : Filter.Tendsto (fun x => (f x).1) l (𝓝 0) :=
      (f.continuousAt hq).fst.tendsto.mono_left inf_le_right
    have h₁ : ∀ᶠ x in l, x ∈ e.source :=
      Filter.Eventually.filter_mono inf_le_left (e.open_source.mem_nhds hp)
    have h₂ : ∀ᶠ x in l, x ∈ f.source :=
      Filter.Eventually.filter_mono inf_le_right (f.open_source.mem_nhds hq)
    have heq : (0:ℂ) * 0 = 1 := by
      apply tendsto_nhds_unique_of_eventuallyEq (he.mul hf) tendsto_const_nhds
      filter_upwards [h₁, h₂] with x hx hy
      rcases x with ⟨_ | b,v⟩
      · exact False.elim ((show (none : Option ℂ) ≠ none from hx) rfl)
      · have hb : b ≠ 0 := fun h => (show some b ≠ some 0 from hy) (congrArg some h)
        exact mul_inv_cancel₀ hb
    simp at heq
  apply t2Space_iff_disjoint_nhds.mpr
  rintro ⟨_ | x,z⟩ ⟨_ | y,w⟩ h
  · exact separate f (by change none ≠ some (0:ℂ); simp) (by change none ≠ some (0:ℂ); simp) h
  · by_cases hy : y = 0
    · subst y; exact (poles w z).symm
    exact separate f (by change none ≠ some (0:ℂ); simp) (by change some y ≠ some 0; simpa using hy) h
  · by_cases hx : x = 0
    · subst x; exact poles z w
    exact separate f (by change some x ≠ some 0; simpa using hx) (by change none ≠ some (0:ℂ); simp) h
  · exact separate e (by change some x ≠ none; simp) (by change some y ≠ none; simp) h

private lemma lineSpace (m : ℕ) : LineManifold m :=
  ⟨core m, ⟨north, south m, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩,
    hausdorff m, manifolds m⟩


/- 商映射将 Euler 角变为纤维角 mψ/2。 -/
private lemma phaseAction (m : ℕ) (p : U) (ψ : ℝ) (_hp : p.1 ≠ 0) :
    chartMap m (turn ψ p) = ((chartMap m p).1, phase m ψ * (chartMap m p).2) := by
  simp only [chartMap, turn, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _), mul_pow, ← Complex.exp_nat_mul]
  unfold phase
  push_cast
  ring_nf

private lemma periods (m : ℕ) (hm : 0 < m) (s : ℝ) :
    phase m s = 1 ↔ ∃ k : ℤ, s = k * (4 * Real.pi / m) := by
  unfold phase
  rw [← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro k
  constructor
  · intro h
    have hi := congrArg Complex.im h
    simp at hi
    field_simp
    linarith
  · intro h
    rw [h]
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
    ring

private lemma dpolar (m : ℕ) (t ψ dt dψ : ℝ) :
    HasDerivAt (fun u : ℝ => polarPoint m (t + u*dt) (ψ + u*dψ))
      (polarVelocity m t ψ dt dψ) 0 := by
  have lin (x y : ℝ) : HasDerivAt (fun u : ℝ => x + u*y) y 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const y).const_add x)
  have h := (((((lin ψ dψ).const_mul (m : ℝ)).div_const 2).ofReal_comp).mul_const I).cexp
  have k := h.mul (lin t dt).ofReal_comp
  have e : phase m ψ * (↑((m:ℝ) * dψ / 2) * I) * ↑t + phase m ψ * ↑dt =
      phase m ψ * ((dt : ℂ) + I * ↑(t * m * dψ / 2)) := by
    push_cast
    ring
  unfold phase at e
  simpa only [polarPoint, polarVelocity, phase, Pi.mul_apply, zero_mul, add_zero, e]
    using (hasDerivAt_const (0:ℝ) (0:ℂ)).prodMk k

private lemma polarFormula (n m : ℕ) (hm : 0 < m) (a t ψ dt dψ : ℝ) (ht : t ≠ 0) :
    punctured n m a (polarPoint m t ψ) (polarVelocity m t ψ dt dψ) =
      radial n a (t^2) * dt^2 + t^2 * ((t^2 + n * a^2) / (t^2 + a^2)) * (dψ / 2)^2 := by
  have h : normSq (phase m ψ) = 1 := phase_unit _
  have hJ : J m (polarPoint m t ψ) (polarVelocity m t ψ dt dψ) =
      J m (0, t) (0, (dt : ℂ) + I * ↑(t * m * dψ / 2)) := by
    have hc : conj (phase m ψ) * phase m ψ = 1 := by rw [mul_comm, mul_conj, h, ofReal_one]
    simp only [J, covD, polarPoint, polarVelocity, map_mul, map_zero,
      zero_div, mul_zero, add_zero]
    generalize (dt : ℂ) + I * ↑(t * m * dψ / 2) = b
    linear_combination ((A 0 ^ m : ℝ) : ℂ) * conj (t : ℂ) * b * hc
  have hW : W m (polarPoint m t ψ) = W m (0, t) := by
    simp only [W, polarPoint, normSq_mul, h, one_mul]
  rw [← normalPlane n m hm a t dt dψ ht]
  unfold punctured
  rw [hJ, hW]
  rfl

/- 将径向弧长的导数和周长的一阶系数相除，得到实际锥角。 -/
private lemma radiusLimit (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun t => radialLength n a t / t) (𝓝[>] 0) (𝓝 (Real.sqrt (1 / (n:ℝ)))) := by
  have hc : Continuous (fun u : ℝ => Real.sqrt (radial n a (u^2))) := by
    unfold radial
    fun_prop (disch := intros; positivity)
  have hd : HasDerivAt (radialLength n a) (Real.sqrt (radial n a (0^2))) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : radial n a (0^2) = 1 / (n:ℝ) := by
    simp only [radial, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    field_simp
  rw [he] at hd
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE _)
  apply hs.congr'
  filter_upwards with t
  simp [slope_def_field, radialLength]

private lemma circleLimit (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun t => circleLength n m a t / t) (𝓝[>] 0)
      (𝓝 (4 * Real.pi / m * Real.sqrt (n:ℝ) * (1 / 2))) := by
  let f := fun t : ℝ => 4 * Real.pi / m * Real.sqrt ((t^2 + n*a^2) / (t^2 + a^2)) * (1 / 2)
  have hc : Continuous f := by
    unfold f
    fun_prop (disch := intros; positivity)
  have h0 : f 0 = 4 * Real.pi / m * Real.sqrt (n:ℝ) * (1 / 2) := by
    simp [f, ha.ne']
  rw [← h0]
  apply (hc.continuousWithinAt (x := (0:ℝ)) (s := Set.Ioi 0)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [circleLength, polarFormula n m hm a t 0 0 1 ht.ne']
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
    Real.sqrt_mul (show 0 ≤ t^2 * ((t^2 + n*a^2) / (t^2 + a^2)) by positivity),
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1 / 2)]
  unfold f
  field_simp

private lemma coneAngle (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun t => circleLength n m a t / radialLength n a t)
      (𝓝[>] 0) (𝓝 (2 * Real.pi * n / m)) := by
  have he : 4 * Real.pi / m * Real.sqrt (n:ℝ) * (1 / 2) / Real.sqrt (1 / (n:ℝ)) =
      2 * Real.pi * n / m := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, div_div_eq_mul_div, div_one]
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    linear_combination 2 * Real.pi / m * hsq
  rw [← he]
  apply ((circleLimit n m hn hm a ha).div (radiusLimit n hn a ha) (by positivity)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  exact div_div_div_cancel_right₀ ht.ne' _ _

/- 商映射在两个图上的像和纤维，包括第一坐标为零的情形。 -/
private lemma projectImage (m : ℕ) (hm : 0 < m) :
    Set.image (project m) {p : U | p ≠ 0} = {z : Total | z.2 ≠ 0} := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    change (project m p).2 ≠ 0
    by_cases h : p.1 = 0
    · have h₂ : p.2 ≠ 0 := fun he => hp (Prod.ext h he)
      simpa only [project, if_pos h] using pow_ne_zero m h₂
    · simpa only [project, if_neg h, chartMap] using pow_ne_zero m h
  · intro hz
    change z.2 ≠ 0 at hz
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq z.2 hm
    have h : b ≠ 0 := by
      intro h0
      rw [h0, zero_pow hm.ne'] at hb
      exact hz hb.symm
    rcases z with ⟨_ | x,w⟩
    · refine ⟨(0,b), ?_, ?_⟩
      · exact fun e => h (congrArg Prod.snd e)
      · simp [project, hb]
    · refine ⟨(b,x*b), ?_, ?_⟩
      · exact fun e => h (congrArg Prod.fst e)
      · simp [project, h, chartMap, hb]

private lemma projectFibers (p q : U) (_hp : p ≠ 0) (_hq : q ≠ 0) :
    (project 1 p = project 1 q ↔ p = q) ∧
    (project 2 p = project 2 q ↔ p = q ∨ p = -q) := by
  by_cases h : p.1 = 0 <;> by_cases k : q.1 = 0
  · simp [project, h, k, Prod.ext_iff, sq_eq_sq_iff_eq_or_eq_neg]
  · simp [project, h, k, Prod.ext_iff, Ne.symm k]
  · simp [project, h, k, Prod.ext_iff]
  · simpa only [project, if_neg h, if_neg k, Prod.mk.injEq, Option.some.injEq, Prod.ext_iff]
      using quotient p q h k

/- 以 r 为半径的标准形式。 -/
private lemma dnorm (x y : ℂ) :
    HasDerivAt (fun u : ℝ => normSq (x + u • y)) (2 * (conj x * y).re) 0 := by
  have lin (a b : ℝ) : HasDerivAt (fun u : ℝ => a + u*b) b 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a)
  have f := lin x.re y.re
  have g := lin x.im y.im
  have h := (f.mul f).add (g.mul g)
  have he : 2 * (conj x * y).re =
      y.re * x.re + x.re * y.re + (y.im * x.im + x.im * y.im) := by
    simp only [mul_re, conj_re, conj_im]
    ring
  rw [he]
  simp only [normSq_apply, add_re, add_im, smul_re, smul_im, smul_eq_mul, zero_mul, add_zero] at h ⊢
  exact h

private lemma Jreal (m : ℕ) (p v : U) :
    (J m p v).re = A p.1 ^ m * ((conj p.2 * v.2).re +
      m * normSq p.2 * (conj p.1 * v.1).re / A p.1) := by
  have he : J m p v = ↑(A p.1 ^ m : ℝ) * (conj p.2 * v.2 +
      ↑((m:ℝ) * normSq p.2 / A p.1) * (conj p.1 * v.1)) := by
    unfold J covD
    rw [ofReal_div, ofReal_mul, ofReal_natCast, ← mul_conj]
    ring
  rw [he]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re]
  ring

private lemma dW (m : ℕ) (hm : 0 < m) (p v : U) :
    HasDerivAt (fun u : ℝ => W m (p + u • v)) (2 * (J m p v).re) 0 := by
  have h := (((dnorm p.1 v.1).const_add 1).pow m).mul (dnorm p.2 v.2)
  have e : (m:ℝ) * A p.1 ^ (m-1) * (2 * (conj p.1 * v.1).re) * normSq p.2 +
      A p.1 ^ m * (2 * (conj p.2 * v.2).re) = 2 * (J m p v).re := by
    rw [Jreal]
    have hA := apos p.1
    have hp : A p.1 ^ m = A p.1 ^ (m-1) * A p.1 := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hp]
    field_simp
    ring
  simp only [Pi.pow_apply, zero_smul, add_zero] at h
  rw [← e]
  exact h

private lemma splitProfile (n : ℕ) (a w : ℝ) (ha : 0 < a) (hw : 0 < w) :
    profile n a (w + a^2) = w * (w + n * a^2) / (w + a^2)^2 := by
  unfold profile
  field_simp
  ring

private lemma standardMetric (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (a : ℝ) (ha : 0 < a) :
    LeBrunFormula n m a := by
  intro p v hz
  have hw := wpos m p hz
  have hr : 0 < W m p + a^2 := by positivity
  have hs : radius m a p ^ 2 = W m p + a^2 := Real.sq_sqrt hr.le
  constructor
  · have hd := (dW m hm p v).add_const (a^2)
    have hd' := hd.sqrt (by simpa using hr.ne')
    simpa only [zero_smul, add_zero, radius, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
      using hd'
  · rw [div_pow, hs, splitProfile n a _ ha hw]
    unfold punctured radial angular hopf
    have hA := apos p.1
    field_simp
    ring

end
end OMA.S_mo_510146_c2

open OMA.S_mo_510146_c2

theorem OMA.solution : type_of% @OMA.S_mo_510146_c2.main := by
  refine ⟨fun θ φ ψ => ⟨sphere θ φ ψ, angles θ φ ψ⟩, lineSpace, charts, projectFibers,
    fun m hm => ⟨projectImage m hm, phaseAction m, periods m hm, dpolar m⟩, ?_⟩
  intro n m hn hm a ha
  refine ⟨standardMetric n m hn hm a ha, polarFormula n m hm a, coneAngle n m hn hm a ha,
    forced n m hn hm a ha, ?_⟩
  rintro rfl
  exact fillsSelf _ hn a ha
