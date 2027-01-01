import OMAStatements.S_mo_196186_c2

open MeasureTheory Set Filter Topology
open scoped BigOperators FourierTransform Real ENNReal

namespace OMA.P_mo_196186_c2

open OMA.S_mo_196186_c2

/-! ### 0. Fourier integral and cocompact helpers -/

lemma fourier_real_eq_exp (f : ℝ → ℂ) (w : ℝ) :
    𝓕 f w = ∫ v : ℝ, Complex.exp (-2 * π * Complex.I * ((v * w : ℝ) : ℂ)) * f v := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only; rw [smul_eq_mul]; congr 2; push_cast; ring

lemma tendsto_affine_cocompact {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Tendsto (fun t : ℝ => (t + s) * a) (cocompact ℝ) (cocompact ℝ) := by
  rw [cocompact_eq_atBot_atTop, Filter.tendsto_sup]
  constructor
  · exact Filter.Tendsto.mono_right
      ((tendsto_id.atBot_add tendsto_const_nhds).atBot_mul_const ha) le_sup_left
  · exact Filter.Tendsto.mono_right
      ((tendsto_id.atTop_add tendsto_const_nhds).atTop_mul_const ha) le_sup_right

/-! ### 1. Basic properties of primitive Dirichlet characters and Gauss sums -/

lemma norm_char_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · have hpow : χ a ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow]
      have hval : a ^ Fintype.card (ZMod q)ˣ = 1 := by
        rw [← ha.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
      rw [hval, map_one]
    have hnorm_pow : ‖χ a‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hcard_pos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    by_contra hlt
    push Not at hlt
    have : 1 < ‖χ a‖ ^ Fintype.card (ZMod q)ˣ := one_lt_pow₀ hlt hcard_pos.ne'
    linarith
  · rw [MulChar.map_nonunit χ ha, norm_zero]
    norm_num

lemma norm_char_eq_one_of_isUnit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a) : ‖χ a‖ = 1 := by
  have hpow : χ a ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← map_pow]
    have hval : a ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← ha.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    rw [hval, map_one]
  have hnorm_pow : ‖χ a‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hcard_pos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
  rcases lt_trichotomy ‖χ a‖ 1 with h | h | h
  · exfalso
    have : ‖χ a‖ ^ Fintype.card (ZMod q)ˣ < 1 :=
      pow_lt_one₀ (norm_nonneg _) h hcard_pos.ne'
    linarith
  · exact h
  · exfalso
    have : 1 < ‖χ a‖ ^ Fintype.card (ZMod q)ˣ := one_lt_pow₀ h hcard_pos.ne'
    linarith

lemma char_inv_eq_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    χ⁻¹ a = starRingEnd ℂ (χ a) := by
  by_cases ha : IsUnit a
  · have hmul : χ a * χ⁻¹ a = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply ha]
    have hnorm : ‖χ a‖ = 1 := norm_char_eq_one_of_isUnit χ ha
    have hmul2 : χ a * starRingEnd ℂ (χ a) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    have hne : χ a ≠ 0 := by intro hz; rw [hz, zero_mul] at hmul; exact zero_ne_one hmul
    exact mul_left_cancel₀ hne (hmul.trans hmul2.symm)
  · rw [MulChar.map_nonunit χ⁻¹ ha, MulChar.map_nonunit χ ha, map_zero]

lemma stdAddChar_eq_exp {q : ℕ} [NeZero q] (a : ZMod q) :
    ZMod.stdAddChar a = Complex.exp (2 * π * Complex.I * ((a.val : ℝ) : ℂ) / (q : ℂ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  simp only [Complex.ofReal_natCast]

lemma stdAddChar_intCast_eq_exp {q : ℕ} [NeZero q] (k : ℤ) :
    ZMod.stdAddChar (k : ZMod q) =
      Complex.exp (2 * π * Complex.I * ((k : ℝ) : ℂ) / (q : ℂ)) := by
  rw [stdAddChar_eq_exp]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hmod : ((k : ZMod q).val : ℤ) = k % (q : ℤ) := ZMod.val_intCast k
  have hdiv : (k : ℤ) = (k % (q : ℤ)) + (q : ℤ) * (k / (q : ℤ)) := (Int.emod_add_mul_ediv k q).symm
  have hr : ((k : ℝ) : ℂ) = (((k : ZMod q).val : ℝ) : ℂ) + (q : ℂ) * ((k / (q : ℤ) : ℤ) : ℂ) := by
    have h1 : (k : ℂ) = (((k : ZMod q).val : ℤ) : ℂ) + (q : ℂ) * ((k / (q : ℤ) : ℤ) : ℂ) := by
      rw [hmod]; exact_mod_cast hdiv
    push_cast at h1 ⊢
    exact h1
  rw [hr, show 2 * ↑π * Complex.I * ((((k : ZMod q).val : ℝ) : ℂ) + (q : ℂ) * ((k / (q : ℤ) : ℤ) : ℂ)) / (q : ℂ) =
      2 * ↑π * Complex.I * (((k : ZMod q).val : ℝ) : ℂ) / (q : ℂ) +
      ((k / (q : ℤ) : ℤ) : ℂ) * (2 * ↑π * Complex.I) by field_simp [hq]]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma conj_stdAddChar {q : ℕ} [NeZero q] (a : ZMod q) :
    starRingEnd ℂ (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have h1 : ZMod.stdAddChar a = Complex.exp (((2 * π * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [stdAddChar_eq_exp]; congr 1; push_cast; ring
  have h2 : starRingEnd ℂ (ZMod.stdAddChar a) =
      Complex.exp (((-(2 * π * (a.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [h1, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [h2, show (-a : ZMod q) = ((-(a.val : ℤ) : ℤ) : ZMod q) by simp, stdAddChar_intCast_eq_exp]
  congr 1; push_cast; ring

lemma stdAddChar_sum_orth {q : ℕ} [NeZero q] (t : ZMod q) :
    ∑ m : ZMod q, ZMod.stdAddChar (m * t) = if t = 0 then (q : ℂ) else 0 := by
  by_cases ht : t = 0
  · subst ht; simp
  · rw [if_neg ht]
    have hne : ZMod.stdAddChar.mulShift t ≠ 1 := by
      intro heq
      have hprim := ZMod.isPrimitive_stdAddChar q
      have h1 : ZMod.stdAddChar t = 1 := by
        have := congrArg (fun f : AddChar (ZMod q) ℂ => f 1) heq
        simpa [AddChar.mulShift_apply] using this
      have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      rw [stdAddChar_eq_exp] at h1
      rw [show 2 * ↑π * Complex.I * ((t.val : ℝ) : ℂ) / (q : ℂ) =
          (((2 * π * (t.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring] at h1
      have h2 := Complex.exp_eq_one_iff.mp h1
      rcases h2 with ⟨k, hk⟩
      have hreal : (t.val : ℝ) / (q : ℝ) = (k : ℝ) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have : ((2 * π * (t.val : ℝ) / (q : ℝ) : ℝ) : ℂ) / (2 * ↑π) = (k : ℂ) := by
          have := congrArg (fun z : ℂ => z / Complex.I) hk
          simp only [mul_div_cancel_right₀ _ hI] at this
          have := congrArg (fun z : ℂ => z / (2 * ↑π)) this
          convert this using 1; field_simp [hpi]
        have hr : (2 * π * (t.val : ℝ) / (q : ℝ)) / (2 * π) = (k : ℝ) := by exact_mod_cast this
        rw [show (2 * π * (t.val : ℝ) / (q : ℝ)) / (2 * π) = (t.val : ℝ) / (q : ℝ) by
          field_simp [Real.pi_ne_zero]] at hr
        exact hr
      have h0 : 0 ≤ (t.val : ℝ) / (q : ℝ) := by positivity
      have hlt : (t.val : ℝ) / (q : ℝ) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < q)]
        exact_mod_cast t.val_lt
      have hk0 : k = 0 := by
        have hkr0 : (0 : ℝ) ≤ (k : ℝ) := by linarith
        have hkr1 : (k : ℝ) < 1 := by linarith
        have h0' : (0 : ℤ) ≤ k := by exact_mod_cast hkr0
        have h1' : k < 1 := by exact_mod_cast hkr1
        omega
      rw [hk0, Int.cast_zero, div_eq_zero_iff] at hreal
      rcases hreal with hv | hqz
      · have : t.val = 0 := by exact_mod_cast hv
        exact ht (by rw [← ZMod.natCast_zmod_val t, this, Nat.cast_zero])
      · exact hq hqz
    have hsum : ∑ m : ZMod q, ZMod.stdAddChar (m * t) =
        ∑ m : ZMod q, (ZMod.stdAddChar.mulShift t) m :=
      Finset.sum_congr rfl fun m _ => by simp [AddChar.mulShift_apply, mul_comm]
    rw [hsum]
    exact AddChar.sum_eq_zero_of_ne_one hne

lemma norm_gaussSum_eq_sqrt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
  have hsum1 : ∑ m : ZMod q, ‖gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q))‖ ^ 2 =
      (Fintype.card (ZMod q)ˣ : ℝ) * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 := by
    have ht : ∀ m : ZMod q, ‖gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q))‖ ^ 2 =
        ‖χ⁻¹ m‖ ^ 2 * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 := fun m => by
      rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ m,
        norm_mul, mul_pow]
    simp_rw [ht, ← Finset.sum_mul]
    congr 1
    have hcard : ∑ m : ZMod q, ‖χ⁻¹ m‖ ^ 2 = ∑ m : ZMod q, if IsUnit m then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : IsUnit m
      · simp [hm, norm_char_eq_one_of_isUnit χ⁻¹ hm]
      · simp [hm, MulChar.map_nonunit χ⁻¹ hm]
    rw [hcard, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      mul_one]
    have hbij : (Finset.univ.filter (fun m : ZMod q => IsUnit m)).card = Fintype.card (ZMod q)ˣ := by
      refine Finset.card_bij (fun m hm => (Finset.mem_filter.mp hm).2.unit) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro m₁ hm₁ m₂ hm₂ h
        have := congrArg Units.val h
        simpa [(Finset.mem_filter.mp hm₁).2.unit_spec, (Finset.mem_filter.mp hm₂).2.unit_spec] using this
      · intro u _
        exact ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, by ext; simp⟩
    exact_mod_cast hbij
  have hsum2 : (∑ m : ZMod q, ((‖gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q))‖ ^ 2 : ℝ) : ℂ)) =
      (q : ℂ) * (Fintype.card (ZMod q)ˣ : ℂ) := by
    have hexp : ∀ m : ZMod q, ((‖gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q))‖ ^ 2 : ℝ) : ℂ) =
        ∑ a : ZMod q, ∑ b : ZMod q, χ a * χ⁻¹ b * ZMod.stdAddChar (m * (a - b)) := by
      intro m
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      simp only [gaussSum, AddChar.mulShift_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← char_inv_eq_conj, conj_stdAddChar,
        show χ a * ZMod.stdAddChar (m * a) * (χ⁻¹ b * ZMod.stdAddChar (-(m * b))) =
          χ a * χ⁻¹ b * (ZMod.stdAddChar (m * a) * ZMod.stdAddChar (-(m * b))) by ring,
        ← AddChar.map_add_eq_mul]
      congr 2; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ a : ZMod q,
        ∑ m : ZMod q, ∑ b : ZMod q, χ a * χ⁻¹ b * ZMod.stdAddChar (m * (a - b)) =
        ∑ b : ZMod q, χ a * χ⁻¹ b * ∑ m : ZMod q, ZMod.stdAddChar (m * (a - b)) := fun a => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hswap, stdAddChar_sum_orth]
    have hdiag : ∀ a : ZMod q,
        ∑ b : ZMod q, χ a * χ⁻¹ b * (if a - b = 0 then (q : ℂ) else 0) =
        (q : ℂ) * (if IsUnit a then 1 else 0) := fun a => by
      rw [Finset.sum_eq_single a]
      · simp only [sub_self, ↓reduceIte]
        by_cases ha : IsUnit a
        · have hmul : χ a * χ⁻¹ a = 1 := by
            rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply ha]
          simp [ha, hmul]
        · simp [ha, MulChar.map_nonunit χ ha]
      · intro b _ hba
        have : a - b ≠ 0 := sub_ne_zero.mpr hba.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp_rw [hdiag, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    have hbij : (Finset.univ.filter (fun m : ZMod q => IsUnit m)).card = Fintype.card (ZMod q)ˣ := by
      refine Finset.card_bij (fun m hm => (Finset.mem_filter.mp hm).2.unit) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro m₁ hm₁ m₂ hm₂ h
        have := congrArg Units.val h
        simpa [(Finset.mem_filter.mp hm₁).2.unit_spec, (Finset.mem_filter.mp hm₂).2.unit_spec] using this
      · intro u _
        exact ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, by ext; simp⟩
    exact_mod_cast hbij
  have hsum2_r : ∑ m : ZMod q, ‖gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q))‖ ^ 2 =
      (q : ℝ) * (Fintype.card (ZMod q)ˣ : ℝ) := by exact_mod_cast hsum2
  have hphi_pos : (0 : ℝ) < (Fintype.card (ZMod q)ˣ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsq : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
    nlinarith [hsum1, hsum2_r, hphi_pos]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

lemma rootNumber_props {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    ‖rootNumber χ‖ = 1 ∧
    rootNumber χ = χ (-1) * ((Real.sqrt q : ℂ) / gaussSum χ⁻¹ ZMod.stdAddChar) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hnorm_g := norm_gaussSum_eq_sqrt χ hχ
  have hunit : ‖rootNumber χ‖ = 1 := by
    unfold rootNumber
    rw [norm_div, hnorm_g, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos,
      div_self hsq_pos.ne']
  have hconj : starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) =
      χ (-1) * gaussSum χ⁻¹ ZMod.stdAddChar := by
    simp only [gaussSum, map_sum, map_mul]
    have hstep : ∀ a : ZMod q, starRingEnd ℂ (χ a) * starRingEnd ℂ (ZMod.stdAddChar a) =
        χ⁻¹ a * ZMod.stdAddChar (-a) := fun a => by
      rw [char_inv_eq_conj, conj_stdAddChar]
    simp_rw [hstep]
    rw [← Equiv.sum_comp (Equiv.neg (ZMod q))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Equiv.neg_apply, neg_neg]
    have hm1 : χ⁻¹ (-a) = χ⁻¹ (-1) * χ⁻¹ a := by
      rw [show -a = (-1 : ZMod q) * a by ring, map_mul]
    have hm2 : χ⁻¹ (-1) = χ (-1) := by
      have hsq1 : χ (-1) * χ (-1) = 1 := by
        rw [← map_mul, show (-1 : ZMod q) * (-1) = 1 by ring, map_one]
      have hinv1 : χ (-1) * χ⁻¹ (-1) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (isUnit_one.neg)]
      have hne : χ (-1) ≠ 0 := by intro hz; rw [hz, zero_mul] at hsq1; exact zero_ne_one hsq1
      exact mul_left_cancel₀ hne (hinv1.trans hsq1.symm)
    rw [hm1, hm2]; ring
  have hprod : gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar = χ (-1) * (q : ℂ) := by
    have h1 : gaussSum χ ZMod.stdAddChar * starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) = (q : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_g, Real.sq_sqrt hq_pos.le]
      push_cast; rfl
    rw [hconj] at h1
    have hχsq : χ (-1) * χ (-1) = 1 := by
      rw [← map_mul, show (-1 : ZMod q) * (-1) = 1 by ring, map_one]
    calc gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar
        = χ (-1) * (χ (-1) * (gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar)) := by
            rw [← mul_assoc, hχsq, one_mul]
      _ = χ (-1) * (gaussSum χ ZMod.stdAddChar * (χ (-1) * gaussSum χ⁻¹ ZMod.stdAddChar)) := by ring
      _ = χ (-1) * (q : ℂ) := by rw [h1]
  have hgnz : gaussSum χ⁻¹ ZMod.stdAddChar ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hprod
    have hχnz : χ (-1) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod
      have : χ (-1) * χ (-1) = 1 := by rw [← map_mul, show (-1 : ZMod q) * (-1) = 1 by ring, map_one]
      rw [h0, zero_mul] at this; exact zero_ne_one this
    have hqnz : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    exact (mul_ne_zero hχnz hqnz) hprod.symm
  refine ⟨hunit, ?_⟩
  unfold rootNumber
  have hsqc : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  have hq_eq : (q : ℂ) = (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq_pos.le]
    exact Complex.ofReal_natCast q |>.symm
  field_simp [hsqc, hgnz]
  rw [hprod, hq_eq]
  ring

/-! ### 2. Standard twisted Poisson summation (continuous with power decay) -/

lemma fourier_comp_affine (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (s w : ℝ) :
    𝓕 (fun t : ℝ => f ((t + s) * a)) w =
      Complex.exp (2 * π * Complex.I * ((w * s : ℝ) : ℂ)) * ((a : ℂ)⁻¹ * 𝓕 f (w / a)) := by
  simp only [fourier_real_eq_exp]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun u : ℝ => Complex.exp (-2 * π * Complex.I * (((u - s) * w : ℝ) : ℂ)) * f (u * a)) s
  have hstep1 :
      ∫ t : ℝ, Complex.exp (-2 * π * Complex.I * ((t * w : ℝ) : ℂ)) * f ((t + s) * a) =
      ∫ u : ℝ, Complex.exp (-2 * π * Complex.I * (((u - s) * w : ℝ) : ℂ)) * f (u * a) := by
    rw [← hshift]
    refine integral_congr_ae (ae_of_all _ fun t => by simp)
  rw [hstep1]
  have hfac : ∀ u : ℝ,
      Complex.exp (-2 * π * Complex.I * (((u - s) * w : ℝ) : ℂ)) * f (u * a) =
      Complex.exp (2 * π * Complex.I * ((w * s : ℝ) : ℂ)) *
        (Complex.exp (-2 * π * Complex.I * ((u * w : ℝ) : ℂ)) * f (u * a)) := by
    intro u
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hfac, integral_const_mul]
  congr 1
  have hscale := Measure.integral_comp_mul_right (g := fun v : ℝ =>
    Complex.exp (-2 * π * Complex.I * ((v * (w / a) : ℝ) : ℂ)) * f v) a
  have hcongr : (fun u : ℝ => Complex.exp (-2 * π * Complex.I * ((u * w : ℝ) : ℂ)) * f (u * a)) =
      (fun u : ℝ => Complex.exp (-2 * π * Complex.I * (((u * a) * (w / a) : ℝ) : ℂ)) * f (u * a)) := by
    ext u
    have : u * a * (w / a) = u * w := by field_simp [ha.ne']
    rw [this]
  rw [hcongr, hscale, abs_of_pos (inv_pos.mpr ha), Complex.real_smul]
  push_cast
  ring

lemma twisted_poisson_rpow {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {x : ℝ} (hx : 0 < x)
    (f : ℝ → ℂ) (hc : Continuous f) {b : ℝ} (hb : 1 < b)
    (hf : f =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-b)))
    (hFf : 𝓕 f =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-b))) :
    ∑' n : ℤ, χ n * f (n * x / Real.sqrt q) =
      (rootNumber χ / (x : ℂ)) * ∑' m : ℤ, χ⁻¹ m * 𝓕 f (m / (x * Real.sqrt q)) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have ha_pos : 0 < x * Real.sqrt q := mul_pos hx hsq_pos
  set a := x * Real.sqrt q with ha_def
  -- Split LHS over residue classes mod q
  have hsumm_lhs_class : ∀ r : Fin q,
      Summable (fun k : ℤ => f (((r.val : ℝ) / q + k) * a)) := by
    intro r
    have hgc : Continuous (fun t : ℝ => f ((t + (r.val : ℝ) / q) * a)) :=
      hc.comp ((continuous_id.add continuous_const).mul continuous_const)
    have hgb : (fun t : ℝ => f ((t + (r.val : ℝ) / q) * a)) =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-b)) := by
      have ht : Tendsto (fun t : ℝ => (t + (r.val : ℝ) / q) * a) (cocompact ℝ) (cocompact ℝ) :=
        tendsto_affine_cocompact ha_pos ((r.val : ℝ) / q)
      have h1 := hf.comp_tendsto ht
      have h2 : (fun t : ℝ => |(t + (r.val : ℝ) / q) * a| ^ (-b)) =O[cocompact ℝ]
          (fun t : ℝ => |t| ^ (-b)) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨(a / 2) ^ (-b), ?_⟩
        have hmem : ∀ᶠ t : ℝ in cocompact ℝ, 2 * ((r.val : ℝ) / q) ≤ |t| := by
          rw [cocompact_eq_atBot_atTop]
          refine Filter.eventually_sup.mpr ⟨?_, ?_⟩
          · filter_upwards [Filter.Iic_mem_atBot (-(2 * ((r.val : ℝ) / q)))] with t ht
            rw [Set.mem_Iic] at ht
            rw [abs_of_nonpos (by linarith [show 0 ≤ (r.val : ℝ) / q by positivity])]
            linarith
          · filter_upwards [Filter.Ici_mem_atTop (2 * ((r.val : ℝ) / q))] with t ht
            rw [Set.mem_Ici] at ht
            rw [abs_of_nonneg (by linarith [show 0 ≤ (r.val : ℝ) / q by positivity])]
            exact ht
        have hmem2 : ∀ᶠ t : ℝ in cocompact ℝ, 1 ≤ |t| := by
          rw [cocompact_eq_atBot_atTop]
          refine Filter.eventually_sup.mpr ⟨?_, ?_⟩
          · filter_upwards [Filter.Iic_mem_atBot (-1 : ℝ)] with t ht
            rw [Set.mem_Iic] at ht
            rw [abs_of_nonpos (by linarith)]; linarith
          · filter_upwards [Filter.Ici_mem_atTop (1 : ℝ)] with t ht
            rw [Set.mem_Ici] at ht
            rw [abs_of_nonneg (by linarith)]; exact ht
        filter_upwards [hmem, hmem2] with t ht1 ht2
        have hge : a / 2 * |t| ≤ |(t + (r.val : ℝ) / q) * a| := by
          rw [abs_mul, abs_of_pos ha_pos]
          have htri : |t| - |(r.val : ℝ) / q| ≤ |t + (r.val : ℝ) / q| := by
            have := abs_sub_abs_le_abs_sub t (-((r.val : ℝ) / q))
            simpa [sub_neg_eq_add] using this
          rw [abs_of_nonneg (by positivity : 0 ≤ (r.val : ℝ) / q)] at htri
          nlinarith
        have ht_pos : 0 < |t| := by linarith
        have hpow_le : |(t + (r.val : ℝ) / q) * a| ^ (-b) ≤ (a / 2 * |t|) ^ (-b) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
        rw [Real.mul_rpow (by positivity) ht_pos.le] at hpow_le
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hpow_le
      exact h1.trans h2
    exact (summable_of_isBigO (Real.summable_abs_int_rpow hb)
      (hgb.comp_tendsto Int.tendsto_coe_cofinite)).congr fun k => by simp [add_comm]
  have hsumm_rhs : Summable (fun m : ℤ => 𝓕 f (m / a)) := by
    have ht : Tendsto (fun t : ℝ => t / a) (cocompact ℝ) (cocompact ℝ) :=
      (tendsto_affine_cocompact (inv_pos.mpr ha_pos) 0).congr fun t => by simp [div_eq_mul_inv]
    have h1 := hFf.comp_tendsto ht
    have h2 : (fun t : ℝ => |t / a| ^ (-b)) =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-b)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨a ^ b, Eventually.of_forall fun t => ?_⟩
      rw [abs_div, abs_of_pos ha_pos, Real.div_rpow (abs_nonneg t) ha_pos.le,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg ha_pos.le _)),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        show |t| ^ (-b) / a ^ (-b) = a ^ b * |t| ^ (-b) by rw [Real.rpow_neg ha_pos.le]; field_simp]
    exact summable_of_isBigO (Real.summable_abs_int_rpow hb)
      ((h1.trans h2).comp_tendsto Int.tendsto_coe_cofinite)
  -- Reindex n : ℤ as (r, k) : Fin q × ℤ with n = q * k + r
  let e : Fin q × ℤ ≃ ℤ :=
    { toFun := fun p => (q : ℤ) * p.2 + (p.1.val : ℤ)
      invFun := fun n => (⟨(n % (q : ℤ)).toNat, by
          have hq0 : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
          have h1 := Int.emod_nonneg n hq0.ne'
          have h2 := Int.emod_lt_of_pos n hq0
          omega⟩, n / (q : ℤ))
      left_inv := by
        rintro ⟨r, k⟩
        have hq0 : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
        have hmod : ((q : ℤ) * k + (r.val : ℤ)) % (q : ℤ) = (r.val : ℤ) := by
          rw [Int.add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.isLt)]
        have hdiv : ((q : ℤ) * k + (r.val : ℤ)) / (q : ℤ) = k := by
          rw [Int.add_comm, Int.add_mul_ediv_left _ _ hq0.ne',
            Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast r.isLt), zero_add]
        ext <;> simp [hmod, hdiv]
      right_inv := by
        intro n
        have hq0 : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
        have h1 := Int.emod_nonneg n hq0.ne'
        have := Int.emod_add_mul_ediv n (q : ℤ)
        simp only [Int.toNat_of_nonneg h1]
        linarith }
  have hlhs_eq : ∑' n : ℤ, χ n * f (n * x / Real.sqrt q) =
      ∑ r : Fin q, χ (r.val : ZMod q) * ∑' k : ℤ, f (((r.val : ℝ) / q + k) * a) := by
    rw [← e.tsum_eq]
    have hprod_sum : Summable (fun p : Fin q × ℤ => χ (e p) * f ((e p : ℝ) * x / Real.sqrt q)) := by
      refine ((summable_prod_of_nonneg (fun p : Fin q × ℤ =>
        norm_nonneg (χ (e p) * f ((e p : ℝ) * x / Real.sqrt q)))).mpr ⟨?_, ?_⟩).of_norm
      · intro r
        refine ((hsumm_lhs_class r).norm.mul_left ‖χ (r.val : ZMod q)‖).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun k => ?_
        have hχe : χ (e (r, k)) = χ (r.val : ZMod q) := by simp [e]
        have harg : ((e (r, k) : ℝ) * x / Real.sqrt q) = ((r.val : ℝ) / q + k) * a := by
          simp only [e, Equiv.coe_fn_mk, ha_def]
          push_cast
          field_simp [hsq_pos.ne']
          rw [Real.sq_sqrt hq_pos.le]; ring
        rw [hχe, harg, norm_mul]
      · exact summable_of_hasFiniteSupport (Set.toFinite _)
    rw [hprod_sum.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hχe : χ (e (r, k)) = χ (r.val : ZMod q) := by simp [e]
    have harg : ((e (r, k) : ℝ) * x / Real.sqrt q) = ((r.val : ℝ) / q + k) * a := by
      simp only [e, Equiv.coe_fn_mk, ha_def]
      push_cast
      field_simp [hsq_pos.ne']
      rw [Real.sq_sqrt hq_pos.le]; ring
    rw [hχe, harg]
  -- Apply standard Poisson summation to each residue class
  have hclass_poisson : ∀ r : Fin q,
      ∑' k : ℤ, f (((r.val : ℝ) / q + k) * a) =
      ∑' m : ℤ, ZMod.stdAddChar ((m * r.val : ℤ) : ZMod q) * ((a : ℂ)⁻¹ * 𝓕 f (m / a)) := by
    intro r
    let g : ℝ → ℂ := fun t => f ((t + (r.val : ℝ) / q) * a)
    have hgc : Continuous g := hc.comp ((continuous_id.add continuous_const).mul continuous_const)
    have hgb : g =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-b)) := by
      have ht : Tendsto (fun t : ℝ => (t + (r.val : ℝ) / q) * a) (cocompact ℝ) (cocompact ℝ) :=
        tendsto_affine_cocompact ha_pos ((r.val : ℝ) / q)
      have h1 := hf.comp_tendsto ht
      have h2 : (fun t : ℝ => |(t + (r.val : ℝ) / q) * a| ^ (-b)) =O[cocompact ℝ]
          (fun t : ℝ => |t| ^ (-b)) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨(a / 2) ^ (-b), ?_⟩
        have hmem : ∀ᶠ t : ℝ in cocompact ℝ, 2 * ((r.val : ℝ) / q) ≤ |t| := by
          rw [cocompact_eq_atBot_atTop]
          refine Filter.eventually_sup.mpr ⟨?_, ?_⟩
          · filter_upwards [Filter.Iic_mem_atBot (-(2 * ((r.val : ℝ) / q)))] with t ht
            rw [Set.mem_Iic] at ht
            rw [abs_of_nonpos (by linarith [show 0 ≤ (r.val : ℝ) / q by positivity])]; linarith
          · filter_upwards [Filter.Ici_mem_atTop (2 * ((r.val : ℝ) / q))] with t ht
            rw [Set.mem_Ici] at ht
            rw [abs_of_nonneg (by linarith [show 0 ≤ (r.val : ℝ) / q by positivity])]; exact ht
        have hmem2 : ∀ᶠ t : ℝ in cocompact ℝ, 1 ≤ |t| := by
          rw [cocompact_eq_atBot_atTop]
          refine Filter.eventually_sup.mpr ⟨?_, ?_⟩
          · filter_upwards [Filter.Iic_mem_atBot (-1 : ℝ)] with t ht
            rw [Set.mem_Iic] at ht
            rw [abs_of_nonpos (by linarith)]; linarith
          · filter_upwards [Filter.Ici_mem_atTop (1 : ℝ)] with t ht
            rw [Set.mem_Ici] at ht
            rw [abs_of_nonneg (by linarith)]; exact ht
        filter_upwards [hmem, hmem2] with t ht1 ht2
        have hge : a / 2 * |t| ≤ |(t + (r.val : ℝ) / q) * a| := by
          rw [abs_mul, abs_of_pos ha_pos]
          have htri : |t| - |(r.val : ℝ) / q| ≤ |t + (r.val : ℝ) / q| := by
            have := abs_sub_abs_le_abs_sub t (-((r.val : ℝ) / q))
            simpa [sub_neg_eq_add] using this
          rw [abs_of_nonneg (by positivity : 0 ≤ (r.val : ℝ) / q)] at htri
          nlinarith
        have hpow_le := Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith : -b ≤ 0)
        rw [Real.mul_rpow (by positivity) (abs_nonneg t)] at hpow_le
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hpow_le
      exact h1.trans h2
    have hFg_sum : Summable (fun m : ℤ => 𝓕 g m) := by
      refine (hsumm_rhs.norm.mul_left ‖(a : ℂ)⁻¹‖).of_norm_bounded fun m => ?_
      change ‖𝓕 (fun t : ℝ => f ((t + (r.val : ℝ) / q) * a)) m‖ ≤ ‖(a : ℂ)⁻¹‖ * ‖𝓕 f (m / a)‖
      rw [fourier_comp_affine f ha_pos ((r.val : ℝ) / q) m, norm_mul, norm_mul,
        show 2 * ↑π * Complex.I * (((m : ℝ) * ((r.val : ℝ) / q) : ℝ) : ℂ) =
          (((2 * π * ((m : ℝ) * ((r.val : ℝ) / q)) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hgc hb hgb hFg_sum 0
    simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hpois
    have hl : ∑' k : ℤ, f (((r.val : ℝ) / q + k) * a) = ∑' k : ℤ, g k :=
      tsum_congr fun k => by simp [g, add_comm]
    rw [hl, hpois]
    refine tsum_congr fun m => ?_
    change 𝓕 (fun t : ℝ => f ((t + (r.val : ℝ) / q) * a)) m = _
    rw [fourier_comp_affine f ha_pos ((r.val : ℝ) / q) m]
    congr 1
    rw [stdAddChar_intCast_eq_exp]
    congr 1; push_cast; ring
  rw [hlhs_eq]
  simp_rw [hclass_poisson]
  have hterm_sum : ∀ r : Fin q,
      Summable (fun m : ℤ => ZMod.stdAddChar ((m * r.val : ℤ) : ZMod q) * ((a : ℂ)⁻¹ * 𝓕 f (m / a))) := by
    intro r
    refine (hsumm_rhs.norm.mul_left ‖(a : ℂ)⁻¹‖).of_norm_bounded fun m => ?_
    rw [norm_mul, norm_mul, stdAddChar_intCast_eq_exp,
      show 2 * ↑π * Complex.I * (((m * r.val : ℤ) : ℝ) : ℂ) / (q : ℂ) =
        (((2 * π * ((m * r.val : ℤ) : ℝ) / (q : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun r _ => (hterm_sum r).mul_left _)]
  have hfactor : ∀ m : ℤ,
      ∑ r : Fin q, χ (r.val : ZMod q) *
        (ZMod.stdAddChar ((m * r.val : ℤ) : ZMod q) * ((a : ℂ)⁻¹ * 𝓕 f (m / a))) =
      (rootNumber χ / (x : ℂ)) * (χ⁻¹ m * 𝓕 f (m / a)) := by
    intro m
    have hsum_r : ∑ r : Fin q, χ (r.val : ZMod q) * ZMod.stdAddChar ((m * r.val : ℤ) : ZMod q) =
        gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q)) := by
      have heq : ∑ r : Fin q, χ (r.val : ZMod q) * ZMod.stdAddChar ((m * r.val : ℤ) : ZMod q) =
          ∑ r : ZMod q, χ r * ZMod.stdAddChar ((m : ZMod q) * r) := by
        refine Finset.sum_bij (fun r _ => (r.val : ZMod q)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ _ r₂ _ h
          ext
          have := congrArg ZMod.val h
          simpa [ZMod.val_natCast_of_lt r₁.isLt, ZMod.val_natCast_of_lt r₂.isLt] using this
        · intro z _
          exact ⟨⟨z.val, z.val_lt⟩, Finset.mem_univ _, ZMod.natCast_zmod_val z⟩
        · intro r _; simp [mul_comm]
      rw [heq]
      simp [gaussSum, AddChar.mulShift_apply]
    calc ∑ r : Fin q, χ (r.val : ZMod q) *
            (ZMod.stdAddChar ((m * r.val : ℤ) : ZMod q) * ((a : ℂ)⁻¹ * 𝓕 f (m / a)))
        = (∑ r : Fin q, χ (r.val : ZMod q) * ZMod.stdAddChar ((m * r.val : ℤ) : ZMod q)) *
            ((a : ℂ)⁻¹ * 𝓕 f (m / a)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q)) * ((a : ℂ)⁻¹ * 𝓕 f (m / a)) := by rw [hsum_r]
      _ = (χ⁻¹ m * gaussSum χ ZMod.stdAddChar) * ((a : ℂ)⁻¹ * 𝓕 f (m / a)) := by
            rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ m]
      _ = (rootNumber χ / (x : ℂ)) * (χ⁻¹ m * 𝓕 f (m / a)) := by
            unfold rootNumber; rw [ha_def]; push_cast
            have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
            have hsqc : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
            field_simp [hxc, hsqc]
  simp_rw [hfactor]

/-! ### 3. Dirichlet kernel and Dini convergence theorem -/

lemma dirichlet_kernel_sum (N : ℕ) {u : ℝ} (hsin : Real.sin (π * u) ≠ 0) :
    ∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) =
      (Real.sin ((2 * N + 1 : ℝ) * π * u) / Real.sin (π * u) : ℝ) := by
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hsin_c : (Real.sin (π * u) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hsin_exp : ∀ θ : ℝ, 2 * Complex.I * (Real.sin θ : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) := fun θ => by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, show -(θ : ℂ) = -((θ : ℝ) : ℂ) by ring,
      Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  have htel : (∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))) *
      (2 * Complex.I * (Real.sin (π * u) : ℂ)) =
      2 * Complex.I * (Real.sin ((2 * N + 1 : ℝ) * π * u) : ℂ) := by
    rw [hsin_exp (π * u), hsin_exp ((2 * N + 1 : ℝ) * π * u), Finset.sum_mul]
    have hstep : ∀ m : ℤ,
        Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) *
          (Complex.exp ((π * u : ℝ) * Complex.I) - Complex.exp (-(π * u : ℝ) * Complex.I)) =
        Complex.exp ((((1 - 2 * m : ℝ) * π * u : ℝ) : ℂ) * Complex.I) -
        Complex.exp ((((-1 - 2 * m : ℝ) * π * u : ℝ) : ℂ) * Complex.I) := fun m => by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 2 <;> (push_cast; ring)
    simp_rw [hstep]
    induction N with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, Int.cast_zero,
        mul_zero, sub_zero, one_mul]
      push_cast; ring
    | succ N ih =>
      have hset : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1 : -((N + 1 : ℕ) : ℤ) ∉ insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have h2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, ih]
      push_cast at ih ⊢
      have e1 : Complex.exp (((1 - 2 * (-((N : ℂ) + 1))) * π * u) * Complex.I) =
          Complex.exp (((2 * ((N : ℂ) + 1) + 1) * π * u) * Complex.I) := by congr 2; ring
      have e2 : Complex.exp (((-1 - 2 * (-((N : ℂ) + 1))) * π * u) * Complex.I) =
          Complex.exp (((2 * (N : ℂ) + 1) * π * u) * Complex.I) := by congr 2; ring
      have e3 : Complex.exp (((1 - 2 * ((N : ℂ) + 1)) * π * u) * Complex.I) =
          Complex.exp (-((2 * (N : ℂ) + 1) * π * u) * Complex.I) := by congr 2; ring
      have e4 : Complex.exp (((-1 - 2 * ((N : ℂ) + 1)) * π * u) * Complex.I) =
          Complex.exp (-((2 * ((N : ℂ) + 1) + 1) * π * u) * Complex.I) := by congr 2; ring
      rw [e1, e2, e3, e4]
      ring
  have hmul_eq : (∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))) *
      (Real.sin (π * u) : ℂ) = (Real.sin ((2 * N + 1 : ℝ) * π * u) : ℂ) := by
    apply mul_left_cancel₀ h2i
    linear_combination htel
  rw [Complex.ofReal_div]
  exact eq_div_of_mul_eq hsin_c hmul_eq

lemma integral_dirichlet_kernel (N : ℕ) :
    ∫ u : ℝ in Ioc (-(1 / 2 : ℝ)) (1 / 2),
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) = 1 := by
  rw [integral_finsetSum (f := fun (m : ℤ) (u : ℝ) => Complex.exp (-2 * π * Complex.I * (((m : ℝ) : ℂ) * (u : ℂ)))) _ fun m _ =>
    ((by fun_prop : Continuous fun u : ℝ => Complex.exp (-2 * π * Complex.I * (((m : ℝ) : ℂ) * (u : ℂ)))).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp [Measure.real_def, Real.volume_Ioc]
    norm_num
  · intro m _ hm
    have hmc : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc : -2 * π * Complex.I * (m : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hmc
    rw [← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
    have hd : ∀ u ∈ uIcc (-(1 / 2 : ℝ)) (1 / 2),
        HasDerivAt (fun s : ℝ => Complex.exp (-2 * π * Complex.I * ((m : ℝ) * s)) /
          (-2 * π * Complex.I * (m : ℂ)))
          (Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))) u := by
      intro u _
      have hlin : HasDerivAt (fun s : ℝ => -2 * π * Complex.I * ((m : ℝ) * s))
          (-2 * π * Complex.I * (m : ℂ)) u := by
        have hr : HasDerivAt (fun s : ℝ => (m : ℝ) * s) (m : ℝ) u := by
          simpa using (hasDerivAt_id u).const_mul (m : ℝ)
        have hrc : HasDerivAt (fun s : ℝ => (((m : ℝ) * s : ℝ) : ℂ)) (m : ℂ) u := hr.ofReal_comp
        simpa using hrc.const_mul (-2 * π * Complex.I)
      have hexp := (Complex.hasDerivAt_exp _).comp u hlin
      exact (hexp.div_const _).congr_deriv (by rw [mul_div_cancel_right₀ _ hc])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ =>
        Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))).intervalIntegrable _ _)]
    have heq_e : Complex.exp (-2 * π * Complex.I * ((m : ℝ) * (1 / 2 : ℝ))) =
        Complex.exp (-2 * π * Complex.I * ((m : ℝ) * (-(1 / 2 : ℝ)))) := by
      have : -2 * π * Complex.I * ((m : ℝ) * (1 / 2 : ℝ)) =
          -2 * π * Complex.I * ((m : ℝ) * (-(1 / 2 : ℝ))) + ((-m : ℤ) : ℂ) * (2 * π * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hsub0 : Complex.exp (-2 * π * Complex.I * ((m : ℝ) * (1 / 2 : ℝ))) / (-2 * π * Complex.I * (m : ℂ)) -
        Complex.exp (-2 * π * Complex.I * ((m : ℝ) * (-(1 / 2 : ℝ)))) / (-2 * π * Complex.I * (m : ℂ)) = 0 := by
      push_cast at heq_e ⊢
      rw [heq_e, sub_self]
    simpa [Complex.ofReal_neg] using hsub0
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h

lemma jordan_lower {u : ℝ} (hu : |u| ≤ 1 / 2) : 2 * |u| ≤ |Real.sin (π * u)| := by
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by have := abs_le.mp hu; nlinarith [Real.pi_pos]))]
    have h1 := Real.mul_le_sin (by positivity : 0 ≤ π * u)
      (by have := abs_le.mp hu; nlinarith [Real.pi_pos] : π * u ≤ π / 2)
    linarith [Real.pi_pos, show 2 / π * (π * u) = 2 * u by field_simp [Real.pi_ne_zero]]
  · have hpos : 0 ≤ -u := by linarith
    have hle : -u ≤ 1 / 2 := by linarith [(abs_le.mp hu).1]
    rw [abs_of_neg h, show Real.sin (π * u) = -Real.sin (π * (-u)) by rw [mul_neg, Real.sin_neg, neg_neg],
      abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos]))]
    have h1 := Real.mul_le_sin (by positivity : 0 ≤ π * (-u))
      (by nlinarith [Real.pi_pos] : π * (-u) ≤ π / 2)
    linarith [Real.pi_pos, show 2 / π * (π * (-u)) = 2 * (-u) by field_simp [Real.pi_ne_zero]]

lemma riemann_lebesgue_sin (h : ℝ → ℂ) (hh : Integrable h volume) :
    Tendsto (fun N : ℕ => ∫ u : ℝ, h u * (Real.sin ((2 * N + 1 : ℝ) * π * u) : ℂ)) atTop (𝓝 0) := by
  have hrl := Real.tendsto_integral_exp_smul_cocompact h
  have hpos_t : Tendsto (fun N : ℕ => ((2 * N + 1 : ℝ) / 2)) atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    refine Filter.Tendsto.mono_right ?_ le_sup_right
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds |>.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hneg_t : Tendsto (fun N : ℕ => -((2 * N + 1 : ℝ) / 2)) atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    refine Filter.Tendsto.mono_right ?_ le_sup_left
    exact tendsto_neg_atTop_atBot.comp
      (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h1 := hrl.comp hneg_t
  have h2 := hrl.comp hpos_t
  have hdiff : Tendsto (fun N : ℕ =>
      (1 / (2 * Complex.I) : ℂ) *
        ((∫ u : ℝ, 𝐞 (-(u * (-((2 * N + 1 : ℝ) / 2)))) • h u) -
         (∫ u : ℝ, 𝐞 (-(u * ((2 * N + 1 : ℝ) / 2))) • h u))) atTop (𝓝 0) := by
    have ht := (h1.sub h2).const_mul (1 / (2 * Complex.I) : ℂ)
    rw [sub_zero, mul_zero] at ht
    exact ht
  refine hdiff.congr fun N => ?_
  have hint_e : ∀ w : ℝ, Integrable (fun u : ℝ => 𝐞 (-(u * w)) • h u) volume := fun w =>
    hh.norm.mono'
      (((Real.continuous_fourierChar.comp (continuous_id.mul continuous_const).neg).aestronglyMeasurable.smul
        hh.aestronglyMeasurable))
      (ae_of_all _ fun u => by
        rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, norm_mul,
          show (↑(2 * π * -(u * w)) : ℂ) * Complex.I = ((-(2 * π * (u * w)) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [← integral_sub (hint_e _) (hint_e _), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  have he1 : Complex.exp (↑(2 * π * -(u * -((2 * N + 1 : ℝ) / 2))) * Complex.I) =
      Complex.exp (((2 * N + 1 : ℝ) * π * u : ℝ) * Complex.I) := by
    congr 1; push_cast; ring
  have he2 : Complex.exp (↑(2 * π * -(u * ((2 * N + 1 : ℝ) / 2))) * Complex.I) =
      Complex.exp (-(((2 * N + 1 : ℝ) * π * u : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [he1, he2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  field_simp [h2i]
  push_cast; ring

/-! ### 4. Singular-at-zero twisted Poisson summation -/

set_option maxHeartbeats 800000 in
lemma twisted_poisson_singular {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {x : ℝ} (hx : 0 < x) (f : ℝ → ℂ) (hf_int : Integrable f volume)
    (hf_diff : ∀ t : ℝ, t ≠ 0 → DifferentiableAt ℝ f t)
    (b : ℝ) (hb : 1 < b)
    (hf_dec : f =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-b)))
    (hd_dec : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ t : ℝ, r ≤ |t| → ‖deriv f t‖ ≤ C * |t| ^ (-b)) :
    Summable (fun n : ℤ => χ n * f (n * x / Real.sqrt q)) ∧
    Tendsto
      (fun N : ℕ => (rootNumber χ / (x : ℂ)) *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N, χ⁻¹ m * 𝓕 f (m / (x * Real.sqrt q)))
      atTop (𝓝 (∑' n : ℤ, χ n * f (n * x / Real.sqrt q))) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have ha_pos : 0 < x * Real.sqrt q := mul_pos hx hsq_pos
  set a := x * Real.sqrt q with ha_def
  have hχ0 : χ 0 = 0 := by
    have hnu : ¬ IsUnit (0 : ZMod q) := by
      have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
      exact not_isUnit_zero
    exact MulChar.map_nonunit χ hnu
  -- Summability of LHS (since n = 0 contributes 0)
  have hsumm_lhs : Summable (fun n : ℤ => χ n * f (n * x / Real.sqrt q)) := by
    rw [Asymptotics.isBigO_iff] at hf_dec
    rcases hf_dec with ⟨C₀, hC₀⟩
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup] at hC₀
    rcases Filter.eventually_atBot.mp hC₀.1 with ⟨R₁, hR₁⟩
    rcases Filter.eventually_atTop.mp hC₀.2 with ⟨R₂, hR₂⟩
    let R := max (max (-R₁) R₂) 1
    let c₀ := x / Real.sqrt q
    have hc₀ : 0 < c₀ := div_pos hx hsq_pos
    have hfin : {n : ℤ | |(n : ℝ) * c₀| < R}.Finite := by
      refine (Set.finite_Icc (-⌈R / c₀⌉ : ℤ) ⌈R / c₀⌉).subset fun n hn => ?_
      simp only [Set.mem_ofPred_eq] at hn
      have h1 : |(n : ℝ)| ≤ R / c₀ := by
        rw [le_div_iff₀ hc₀]
        have := le_of_lt hn
        rwa [abs_mul, abs_of_pos hc₀] at this
      have h2 := abs_le.mp h1
      exact ⟨by exact_mod_cast (by linarith [Int.le_ceil (R / c₀)] : (-(⌈R / c₀⌉ : ℤ) : ℝ) ≤ n),
             by exact_mod_cast (by linarith [Int.le_ceil (R / c₀)] : (n : ℝ) ≤ (⌈R / c₀⌉ : ℤ))⟩
    refine (summable_of_isBigO (Real.summable_abs_int_rpow hb) ?_)
    rw [Asymptotics.isBigO_iff]
    refine ⟨max C₀ 0 * c₀ ^ (-b), Filter.eventually_cofinite.mpr (hfin.subset fun n hn => ?_)⟩
    by_contra hge
    simp only [Set.mem_ofPred_eq, not_lt] at hge
    have hn_ne : (n : ℝ) ≠ 0 := by
      intro hz; rw [hz, zero_mul, abs_zero] at hge
      linarith [show 1 ≤ R from le_max_right _ _]
    have hbd_f : ‖f ((n : ℝ) * c₀)‖ ≤ C₀ * |(n : ℝ) * c₀| ^ (-b) := by
      rcases le_or_gt 0 ((n : ℝ) * c₀) with hp | hm
      · have : R₂ ≤ (n : ℝ) * c₀ := by
          rw [abs_of_nonneg hp] at hge
          exact (le_trans (le_max_right _ _) (le_max_left _ _)).trans hge
        have hh := hR₂ _ this
        simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hh
        exact hh
      · have : (n : ℝ) * c₀ ≤ R₁ := by
          rw [abs_of_neg hm] at hge
          linarith [le_trans (le_max_left (-R₁) R₂) (le_max_left (max (-R₁) R₂) 1)]
        have hh := hR₁ _ this
        simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hh
        exact hh
    apply hn
    rw [show (n : ℝ) * x / Real.sqrt q = (n : ℝ) * c₀ by ring, norm_mul,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    calc ‖χ n‖ * ‖f ((n : ℝ) * c₀)‖
        ≤ 1 * (C₀ * |(n : ℝ) * c₀| ^ (-b)) :=
            mul_le_mul (norm_char_le_one χ n) hbd_f (norm_nonneg _) (by norm_num)
      _ = C₀ * (c₀ ^ (-b) * |(n : ℝ)| ^ (-b)) := by
            rw [one_mul, abs_mul, abs_of_pos hc₀, Real.mul_rpow (abs_nonneg _) hc₀.le]; ring
      _ ≤ max C₀ 0 * c₀ ^ (-b) * |(n : ℝ)| ^ (-b) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (Real.rpow_nonneg hc₀.le (-b)))
              (Real.rpow_nonneg (abs_nonneg (n : ℝ)) (-b))
  -- Define periodized function G(u) = ∑' n : ℤ, χ n * f ((n + q * u) * x / √q)
  let G : ℝ → ℂ := fun u => ∑' n : ℤ, χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q)
  have hG0 : G 0 = ∑' n : ℤ, χ n * f (n * x / Real.sqrt q) := by simp [G]
  -- Fubini / L¹ bound on Ioc (-1/2) (1/2)
  let I : Set ℝ := Ioc (-(1 / 2 : ℝ)) (1 / 2)
  have hI_meas : MeasurableSet I := measurableSet_Ioc
  have hshift_lint : ∀ n : ℤ,
      ∫⁻ u : ℝ in I, ‖χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q)‖ₑ ≤
      ‖χ n‖ₑ * (ENNReal.ofReal (a⁻¹) *
        ∫⁻ t : ℝ in Ioc (((n : ℝ) / q - 1 / 2) * a) (((n : ℝ) / q + 1 / 2) * a), ‖f t‖ₑ) := by
    intro n
    have hpull : ∀ u : ℝ,
        ‖χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q)‖ₑ =
        ‖χ n‖ₑ * ‖f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q)‖ₑ := fun u => enorm_mul _ _
    simp_rw [hpull]
    rw [lintegral_const_mul' _ _ (enorm_ne_top)]
    gcongr
    have harg : ∀ u : ℝ, ((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q = (u + (n : ℝ) / q) * a := fun u => by
      rw [ha_def]; field_simp [hq_pos.ne', hsq_pos.ne']; rw [Real.sq_sqrt hq_pos.le]; ring
    simp_rw [harg]
    have h1 := lintegral_indicator (μ := volume) hI_meas (fun u : ℝ => ‖f ((u + (n : ℝ) / q) * a)‖ₑ)
    rw [← h1]
    have hsh := lintegral_add_right_eq_self (μ := volume)
      (fun v : ℝ => I.indicator (fun u => ‖f ((u + (n : ℝ) / q) * a)‖ₑ) (v - (n : ℝ) / q)) ((n : ℝ) / q)
    rw [show ∫⁻ u : ℝ, I.indicator (fun u => ‖f ((u + (n : ℝ) / q) * a)‖ₑ) u =
        ∫⁻ v : ℝ, (Ioc ((n : ℝ) / q - 1 / 2) ((n : ℝ) / q + 1 / 2)).indicator
          (fun v => ‖f (v * a)‖ₑ) v by
      have := lintegral_add_right_eq_self (μ := volume)
        (fun v : ℝ => (Ioc ((n : ℝ) / q - 1 / 2) ((n : ℝ) / q + 1 / 2)).indicator
          (fun v => ‖f (v * a)‖ₑ) v) ((n : ℝ) / q)
      rw [← this]
      refine lintegral_congr fun u => ?_
      simp only [Set.indicator_apply, I, mem_Ioc]
      have hmem : u ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) ↔ u + (n : ℝ) / q ∈ Ioc ((n : ℝ) / q - 1 / 2) ((n : ℝ) / q + 1 / 2) := by
        simp only [mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      simp only [mem_Ioc] at hmem
      by_cases hu : -(1 / 2 : ℝ) < u ∧ u ≤ 1 / 2
      · rw [if_pos hu, if_pos (hmem.mp hu)]
      · rw [if_neg hu, if_neg (fun hh => hu (hmem.mpr hh))]]
    have hsc : ∫⁻ v : ℝ, (Ioc ((n : ℝ) / q - 1 / 2) ((n : ℝ) / q + 1 / 2)).indicator
          (fun v => ‖f (v * a)‖ₑ) v =
        ENNReal.ofReal a⁻¹ *
          ∫⁻ t : ℝ in Ioc (((n : ℝ) / q - 1 / 2) * a) (((n : ℝ) / q + 1 / 2) * a), ‖f t‖ₑ := by
      have hmap : Measure.map (a • ·) (volume : Measure ℝ) = ENNReal.ofReal a⁻¹ • volume := by
        simpa [abs_of_pos (inv_pos.mpr ha_pos), Module.finrank_self] using
          Measure.map_addHaar_smul (volume : Measure ℝ) ha_pos.ne'
      have hsc0 : ∫⁻ v : ℝ, (Ioc (((n : ℝ) / q - 1 / 2) * a) (((n : ℝ) / q + 1 / 2) * a)).indicator
            (fun t => ‖f t‖ₑ) (v * a) =
          ENNReal.ofReal |a⁻¹| * ∫⁻ t : ℝ, (Ioc (((n : ℝ) / q - 1 / 2) * a) (((n : ℝ) / q + 1 / 2) * a)).indicator
            (fun t => ‖f t‖ₑ) t := by
        have hm_s : AEMeasurable
            ((Ioc (((n : ℝ) / q - 1 / 2) * a) (((n : ℝ) / q + 1 / 2) * a)).indicator (fun t => ‖f t‖ₑ))
            (Measure.map (a • ·) volume) := by
          rw [hmap]
          exact (hf_int.aestronglyMeasurable.enorm.indicator measurableSet_Ioc).smul_measure _
        have heq := lintegral_map' hm_s (measurable_const_smul a).aemeasurable
        rw [hmap, lintegral_smul_measure, smul_eq_mul] at heq
        rw [abs_of_pos (inv_pos.mpr ha_pos)]
        simpa only [smul_eq_mul, mul_comm a] using heq.symm
      have hcongr : (fun v : ℝ => (Ioc ((n : ℝ) / q - 1 / 2) ((n : ℝ) / q + 1 / 2)).indicator
            (fun v => ‖f (v * a)‖ₑ) v) =
          (fun v : ℝ => (Ioc (((n : ℝ) / q - 1 / 2) * a) (((n : ℝ) / q + 1 / 2) * a)).indicator
            (fun t => ‖f t‖ₑ) (v * a)) := by
        ext v
        have hm : v ∈ Ioc ((n : ℝ) / q - 1 / 2) ((n : ℝ) / q + 1 / 2) ↔
            v * a ∈ Ioc (((n : ℝ) / q - 1 / 2) * a) (((n : ℝ) / q + 1 / 2) * a) := by
          simp only [mem_Ioc]
          constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith
        simp only [Set.indicator_apply, hm]
      rw [hcongr, hsc0, abs_of_pos (inv_pos.mpr ha_pos), lintegral_indicator measurableSet_Ioc]
    exact hsc.le
  have hsum_lint_fin : ∑' n : ℤ,
      ∫⁻ u : ℝ in I, ‖χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q)‖ₑ < ∞ := by
    have hdisj_int : ∀ r : Fin q,
        ∑' k : ℤ, ∫⁻ t : ℝ in Ioc ((((q * k + r.val : ℤ) : ℝ) / q - 1 / 2) * a)
          ((((q * k + r.val : ℤ) : ℝ) / q + 1 / 2) * a), ‖f t‖ₑ = ∫⁻ t : ℝ, ‖f t‖ₑ := by
      intro r
      let s : ℤ → Set ℝ := fun k => Ioc (((k : ℝ) + (r.val : ℝ) / q - 1 / 2) * a)
        (((k : ℝ) + (r.val : ℝ) / q + 1 / 2) * a)
      have heq_s : ∀ k : ℤ, Ioc ((((q * k + r.val : ℤ) : ℝ) / q - 1 / 2) * a)
          ((((q * k + r.val : ℤ) : ℝ) / q + 1 / 2) * a) = s k := fun k => by
        simp only [s]; congr 1 <;> (push_cast; field_simp [hq_pos.ne']; try ring)
      simp_rw [heq_s]
      have hdisj : Pairwise (Function.onFun Disjoint s) := by
        intro k₁ k₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro t ht1 ht2
        simp only [s, mem_Ioc] at ht1 ht2
        rcases lt_or_gt_of_ne hne with h | h
        · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
          nlinarith
        · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h
          nlinarith
      have hunion : (⋃ k : ℤ, s k) = univ := by
        ext t; simp only [mem_iUnion, mem_univ, iff_true, s, mem_Ioc]
        refine ⟨⌈t / a - (r.val : ℝ) / q - 1 / 2⌉, ?_, ?_⟩
        · have hceil := Int.ceil_lt_add_one (t / a - (r.val : ℝ) / q - 1 / 2)
          exact (lt_div_iff₀ ha_pos).mp (by linarith)
        · have hle := Int.le_ceil (t / a - (r.val : ℝ) / q - 1 / 2)
          exact (div_le_iff₀ ha_pos).mp (by linarith)
      rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) hdisj, hunion, Measure.restrict_univ]
    -- Simpler: use floor for hunion above, and reindex by e : Fin q × ℤ ≃ ℤ
    let e : Fin q × ℤ ≃ ℤ :=
      { toFun := fun p => (q : ℤ) * p.2 + (p.1.val : ℤ)
        invFun := fun n => (⟨(n % (q : ℤ)).toNat, by
            have hq0 : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
            have h1 := Int.emod_nonneg n hq0.ne'
            have h2 := Int.emod_lt_of_pos n hq0
            omega⟩, n / (q : ℤ))
        left_inv := by
          rintro ⟨r, k⟩
          have hq0 : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
          have hmod : ((q : ℤ) * k + (r.val : ℤ)) % (q : ℤ) = (r.val : ℤ) := by
            rw [Int.add_comm, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.isLt)]
          have hdiv : ((q : ℤ) * k + (r.val : ℤ)) / (q : ℤ) = k := by
            rw [Int.add_comm, Int.add_mul_ediv_left _ _ hq0.ne',
              Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast r.isLt), zero_add]
          ext <;> simp [hmod, hdiv]
        right_inv := by
          intro n
          have hq0 : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
          have h1 := Int.emod_nonneg n hq0.ne'
          have := Int.emod_add_mul_ediv n (q : ℤ)
          simp only [Int.toNat_of_nonneg h1]; linarith }
    calc ∑' n : ℤ, ∫⁻ u : ℝ in I, ‖χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q)‖ₑ
        ≤ ∑' n : ℤ, ‖χ n‖ₑ * (ENNReal.ofReal a⁻¹ *
            ∫⁻ t : ℝ in Ioc (((n : ℝ) / q - 1 / 2) * a) (((n : ℝ) / q + 1 / 2) * a), ‖f t‖ₑ) :=
            ENNReal.tsum_le_tsum hshift_lint
      _ = ∑ r : Fin q, ∑' k : ℤ, ‖χ (r.val : ZMod q)‖ₑ * (ENNReal.ofReal a⁻¹ *
            ∫⁻ t : ℝ in Ioc ((((q * k + r.val : ℤ) : ℝ) / q - 1 / 2) * a)
              ((((q * k + r.val : ℤ) : ℝ) / q + 1 / 2) * a), ‖f t‖ₑ) := by
            rw [← e.tsum_eq, ENNReal.tsum_prod', tsum_fintype]
            refine Finset.sum_congr rfl fun r _ => tsum_congr fun k => by simp [e]
      _ = ∑ r : Fin q, ‖χ (r.val : ZMod q)‖ₑ * (ENNReal.ofReal a⁻¹ * ∫⁻ t : ℝ, ‖f t‖ₑ) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hdisj_int r]
      _ < ∞ := by
            refine ENNReal.sum_lt_top.mpr fun r _ => ?_
            exact ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_int.2)
  have hqmp_all : ∀ n : ℤ, Measure.QuasiMeasurePreserving
      (fun u : ℝ => ((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) volume volume := by
    intro n
    have : (fun u : ℝ => ((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) =
        (fun v : ℝ => a * v + (n : ℝ) * x / Real.sqrt q) := by
      ext u; rw [ha_def]; field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hq_pos.le]; ring
    rw [this]
    exact (measurePreserving_add_right volume _).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume ha_pos.ne')
  have hm_n : ∀ n : ℤ, AEStronglyMeasurable
      (fun u : ℝ => χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q)) (volume.restrict I) :=
    fun n => (aestronglyMeasurable_const.mul
      (hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving (hqmp_all n))).restrict
  have hlint_sum : ∫⁻ u : ℝ in I, ∑' n : ℤ, ‖χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q)‖ₑ < ∞ := by
    rw [lintegral_tsum fun n => (hm_n n).enorm]
    exact hsum_lint_fin
  have hG_int : IntegrableOn G I volume := by
    refine ⟨?_, ?_⟩
    · let eN : ℕ ≃ ℤ := (Denumerable.eqv ℤ).symm
      have hae_fin : ∀ᵐ u : ℝ ∂(volume.restrict I),
          ∑' n : ℤ, ‖χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q)‖ₑ < ∞ :=
        ae_lt_top' (AEMeasurable.tsum fun n => (hm_n n).enorm) hlint_sum.ne
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N u => ∑ k ∈ Finset.range N,
          χ (eN k) * f (((eN k : ℝ) + (q : ℝ) * u) * x / Real.sqrt q))
        (fun N => (Finset.aestronglyMeasurable_sum (Finset.range N) fun k _ => hm_n (eN k)).congr
          (ae_of_all _ fun u => by simp only [Finset.sum_apply])) ?_
      filter_upwards [hae_fin] with u hu
      have hns : Summable (fun n : ℤ => ‖χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q)‖) := by
        simpa [toReal_enorm] using ENNReal.summable_toReal hu.ne
      have hs : Summable (fun k : ℕ =>
          χ (eN k) * f (((eN k : ℝ) + (q : ℝ) * u) * x / Real.sqrt q)) :=
        hns.of_norm.comp_injective eN.injective
      have ht := hs.hasSum.tendsto_sum_nat
      have hGeq : ∑' k : ℕ, χ (eN k) * f (((eN k : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) = G u :=
        eN.tsum_eq (fun n : ℤ => χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q))
      rwa [hGeq] at ht
    · exact lt_of_le_of_lt (lintegral_mono fun u => enorm_tsum_le_tsum_enorm) hlint_sum
  -- Compute Fourier coefficients of G on I = Ioc (-1/2) (1/2)
  have hcoeff : ∀ m : ℤ,
      ∫ u : ℝ in I, G u * Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) =
      (rootNumber χ / (x : ℂ)) * (χ⁻¹ m * 𝓕 f (m / a)) := by
    intro m
    let e : Fin q × ℤ ≃ ℤ :=
      { toFun := fun p => (q : ℤ) * p.2 + (p.1.val : ℤ)
        invFun := fun n => (⟨(n % (q : ℤ)).toNat, by
            have hq0 : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
            have h1 := Int.emod_nonneg n hq0.ne'
            have h2 := Int.emod_lt_of_pos n hq0
            omega⟩, n / (q : ℤ))
        left_inv := by
          rintro ⟨r, k⟩
          have hq0 : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
          have hmod : ((q : ℤ) * k + (r.val : ℤ)) % (q : ℤ) = (r.val : ℤ) := by
            rw [Int.add_comm, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.isLt)]
          have hdiv : ((q : ℤ) * k + (r.val : ℤ)) / (q : ℤ) = k := by
            rw [Int.add_comm, Int.add_mul_ediv_left _ _ hq0.ne',
              Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast r.isLt), zero_add]
          ext <;> simp [hmod, hdiv]
        right_inv := by
          intro n
          have hq0 : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
          have h1 := Int.emod_nonneg n hq0.ne'
          have := Int.emod_add_mul_ediv n (q : ℤ)
          simp only [Int.toNat_of_nonneg h1]; linarith }
    have hswap : ∫ u : ℝ in I, G u * Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) =
        ∑' n : ℤ, ∫ u : ℝ in I,
          χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) *
            Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) := by
      have hpull : ∀ u : ℝ, G u * Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) =
          ∑' n : ℤ, χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) *
            Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) := fun u => tsum_mul_right.symm
      simp_rw [hpull]
      refine integral_tsum (fun n => ?_) ?_
      · exact ((aestronglyMeasurable_const.mul
          (hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving (hqmp_all n))).mul
          (by fun_prop : Continuous fun u : ℝ =>
            Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))).aestronglyMeasurable).restrict
      · have hnorm_eq : ∀ n : ℤ,
            ∫⁻ u : ℝ in I, ‖χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) *
              Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))‖ₑ =
            ∫⁻ u : ℝ in I, ‖χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q)‖ₑ := by
          intro n; refine lintegral_congr fun u => ?_
          rw [enorm_mul,
            show -2 * π * Complex.I * ((m : ℝ) * u) =
              ((-(2 * π * ((m : ℝ) * u)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            show ‖Complex.exp (((-(2 * π * ((m : ℝ) * u)) : ℝ) : ℂ) * Complex.I)‖ₑ = 1 from by
              rw [enorm_eq_nnnorm, ← ENNReal.coe_one, ENNReal.coe_inj, ← NNReal.coe_inj]
              exact Complex.norm_exp_ofReal_mul_I (-(2 * π * ((m : ℝ) * u))),
            mul_one]
        simp_rw [hnorm_eq]
        exact hsum_lint_fin.ne
    rw [hswap, ← e.tsum_eq]
    have hprod_sum : Summable (fun p : Fin q × ℤ =>
        ∫ u : ℝ in I, χ (e p) * f (((e p : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) *
          Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))) := by
      have hfin_enorm : ∑' n : ℤ, ‖∫ u : ℝ in I,
          χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) *
            Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))‖ₑ < ∞ := by
        calc _ ≤ ∑' n : ℤ, ∫⁻ u : ℝ in I,
                ‖χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) *
                  Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))‖ₑ :=
              ENNReal.tsum_le_tsum fun n => enorm_integral_le_lintegral_enorm _
          _ = ∑' n : ℤ, ∫⁻ u : ℝ in I, ‖χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q)‖ₑ := by
              refine tsum_congr fun n => lintegral_congr fun u => ?_
              rw [enorm_mul, show -2 * π * Complex.I * ((m : ℝ) * u) =
                ((-(2 * π * ((m : ℝ) * u)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                show ‖Complex.exp (((-(2 * π * ((m : ℝ) * u)) : ℝ) : ℂ) * Complex.I)‖ₑ = 1 from by
                  rw [enorm_eq_nnnorm, ← ENNReal.coe_one, ENNReal.coe_inj, ← NNReal.coe_inj]
                  exact Complex.norm_exp_ofReal_mul_I (-(2 * π * ((m : ℝ) * u))),
                mul_one]
          _ < ∞ := hsum_lint_fin
      have hnorm : Summable (fun n : ℤ => ‖∫ u : ℝ in I,
          χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) *
            Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))‖) := by
        simpa [toReal_enorm] using ENNReal.summable_toReal hfin_enorm.ne
      exact hnorm.of_norm.comp_injective e.injective
    rw [hprod_sum.tsum_prod, tsum_fintype]
    have hclass : ∀ r : Fin q,
        ∑' k : ℤ, ∫ u : ℝ in I,
          χ (e (r, k)) * f (((e (r, k) : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) *
            Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) =
        χ (r.val : ZMod q) * ZMod.stdAddChar ((m * r.val : ℤ) : ZMod q) *
          ((a : ℂ)⁻¹ * 𝓕 f (m / a)) := by
      intro r
      let φ : ℝ → ℂ := fun t => f (t * a) * Complex.exp (-2 * π * Complex.I * ((m : ℝ) * t))
      have hφ_int : Integrable φ volume := by
        have hfa : Integrable (fun t : ℝ => f (t * a)) volume := hf_int.comp_mul_right' ha_pos.ne'
        exact hfa.norm.mono'
          (hfa.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : ℝ =>
            Complex.exp (-2 * π * Complex.I * ((m : ℝ) * t))).aestronglyMeasurable)
          (ae_of_all _ fun t => by
            rw [norm_mul, show -2 * π * Complex.I * ((m : ℝ) * t) =
              ((-(2 * π * ((m : ℝ) * t)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one])
      have hterm : ∀ k : ℤ,
          ∫ u : ℝ in I,
            χ (e (r, k)) * f (((e (r, k) : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) *
              Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) =
          χ (r.val : ZMod q) * ZMod.stdAddChar ((m * r.val : ℤ) : ZMod q) *
            ∫ v : ℝ in Ioc ((k : ℝ) + (r.val : ℝ) / q - 1 / 2) ((k : ℝ) + (r.val : ℝ) / q + 1 / 2), φ v := by
        intro k
        have hχe : χ (e (r, k)) = χ (r.val : ZMod q) := by simp [e]
        rw [hχe]
        have hpt : ∀ u : ℝ,
            χ (r.val : ZMod q) * f (((e (r, k) : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) *
              Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) =
            χ (r.val : ZMod q) * ZMod.stdAddChar ((m * r.val : ℤ) : ZMod q) *
              φ (u + ((k : ℝ) + (r.val : ℝ) / q)) := by
          intro u
          have harg : ((e (r, k) : ℝ) + (q : ℝ) * u) * x / Real.sqrt q =
              (u + ((k : ℝ) + (r.val : ℝ) / q)) * a := by
            simp only [e, Equiv.coe_fn_mk, ha_def]; push_cast
            field_simp [hq_pos.ne', hsq_pos.ne']; rw [Real.sq_sqrt hq_pos.le]; ring
          have hexp : Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) =
              ZMod.stdAddChar ((m * r.val : ℤ) : ZMod q) *
                Complex.exp (-2 * π * Complex.I * ((m : ℝ) * (u + ((k : ℝ) + (r.val : ℝ) / q)))) := by
            rw [stdAddChar_intCast_eq_exp, ← Complex.exp_add]
            have : 2 * ↑π * Complex.I * (((m * r.val : ℤ) : ℝ) : ℂ) / (q : ℂ) +
                -2 * ↑π * Complex.I * ((m : ℝ) * (u + ((k : ℝ) + (r.val : ℝ) / q))) =
                -2 * ↑π * Complex.I * ((m : ℝ) * u) + ((-(m * k) : ℤ) : ℂ) * (2 * π * Complex.I) := by
              push_cast; field_simp [Complex.ofReal_ne_zero.mpr hq_pos.ne']; ring
            rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          simp only [φ, harg, hexp]; push_cast; ring
        simp_rw [hpt, integral_const_mul]
        congr 1
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        have hsh := integral_add_right_eq_self (μ := volume)
          (fun v : ℝ => (Ioc ((k : ℝ) + (r.val : ℝ) / q - 1 / 2) ((k : ℝ) + (r.val : ℝ) / q + 1 / 2)).indicator φ v)
          ((k : ℝ) + (r.val : ℝ) / q)
        rw [← hsh]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        have hm : u ∈ I ↔ u + ((k : ℝ) + (r.val : ℝ) / q) ∈
            Ioc ((k : ℝ) + (r.val : ℝ) / q - 1 / 2) ((k : ℝ) + (r.val : ℝ) / q + 1 / 2) := by
          simp only [I, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        dsimp only
        rw [Set.indicator_apply, Set.indicator_apply]
        by_cases hu : u ∈ I
        · rw [if_pos hu, if_pos (hm.mp hu)]
        · rw [if_neg hu, if_neg (fun h => hu (hm.mpr h))]
      simp_rw [hterm, tsum_mul_left]
      congr 1
      let s : ℤ → Set ℝ := fun k => Ioc ((k : ℝ) + (r.val : ℝ) / q - 1 / 2) ((k : ℝ) + (r.val : ℝ) / q + 1 / 2)
      have hdisj : Pairwise (Function.onFun Disjoint s) := by
        intro k₁ k₂ hne; rw [Function.onFun, Set.disjoint_left]; intro v hv1 hv2
        simp only [s, mem_Ioc] at hv1 hv2
        rcases lt_or_gt_of_ne hne with h | h
        · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
          linarith
        · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h
          linarith
      have hunion : (⋃ k : ℤ, s k) = univ := by
        ext v; simp only [mem_iUnion, mem_univ, iff_true, s, mem_Ioc]
        refine ⟨⌈v - (r.val : ℝ) / q - 1 / 2⌉, ?_, ?_⟩
        · linarith [Int.ceil_lt_add_one (v - (r.val : ℝ) / q - 1 / 2)]
        · linarith [Int.le_ceil (v - (r.val : ℝ) / q - 1 / 2)]
      rw [← integral_iUnion (fun _ => measurableSet_Ioc) hdisj hφ_int.integrableOn, hunion,
        Measure.restrict_univ]
      have hsc := Measure.integral_comp_mul_right (g := fun t : ℝ =>
        f t * Complex.exp (-2 * π * Complex.I * ((t * ((m : ℝ) / a) : ℝ) : ℂ))) a
      have hφ_eq : φ = fun v : ℝ =>
          f (v * a) * Complex.exp (-2 * π * Complex.I * (((v * a) * ((m : ℝ) / a) : ℝ) : ℂ)) := by
        ext v; simp only [φ]; congr 2; push_cast; field_simp [ha_pos.ne']
      rw [hφ_eq, hsc, abs_of_pos (inv_pos.mpr ha_pos), Complex.real_smul, fourier_real_eq_exp, Complex.ofReal_inv]
      congr 1; exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
    simp_rw [hclass]
    have hsum_r : ∑ r : Fin q, χ (r.val : ZMod q) * ZMod.stdAddChar ((m * r.val : ℤ) : ZMod q) =
        gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q)) := by
      have heq : ∑ r : Fin q, χ (r.val : ZMod q) * ZMod.stdAddChar ((m * r.val : ℤ) : ZMod q) =
          ∑ r : ZMod q, χ r * ZMod.stdAddChar ((m : ZMod q) * r) := by
        refine Finset.sum_bij (fun r _ => (r.val : ZMod q)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ _ r₂ _ h
          ext; have := congrArg ZMod.val h
          simpa [ZMod.val_natCast_of_lt r₁.isLt, ZMod.val_natCast_of_lt r₂.isLt] using this
        · intro z _; exact ⟨⟨z.val, z.val_lt⟩, Finset.mem_univ _, ZMod.natCast_zmod_val z⟩
        · intro r _; simp [mul_comm]
      rw [heq]; simp [gaussSum, AddChar.mulShift_apply]
    calc ∑ r : Fin q, χ (r.val : ZMod q) * ZMod.stdAddChar ((m * r.val : ℤ) : ZMod q) *
            ((a : ℂ)⁻¹ * 𝓕 f (m / a))
        = (∑ r : Fin q, χ (r.val : ZMod q) * ZMod.stdAddChar ((m * r.val : ℤ) : ZMod q)) *
            ((a : ℂ)⁻¹ * 𝓕 f (m / a)) := (Finset.sum_mul _ _ _).symm
      _ = gaussSum χ (ZMod.stdAddChar.mulShift (m : ZMod q)) * ((a : ℂ)⁻¹ * 𝓕 f (m / a)) := by rw [hsum_r]
      _ = (χ⁻¹ m * gaussSum χ ZMod.stdAddChar) * ((a : ℂ)⁻¹ * 𝓕 f (m / a)) := by
            rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ m]
      _ = (rootNumber χ / (x : ℂ)) * (χ⁻¹ m * 𝓕 f (m / a)) := by
            unfold rootNumber; rw [ha_def]; push_cast
            field_simp [Complex.ofReal_ne_zero.mpr hx.ne', Complex.ofReal_ne_zero.mpr hsq_pos.ne']
  -- Lipschitz bound for G on [-δ, δ] with δ = 1 / (2 q)
  let δ := 1 / (2 * (q : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  let r₀ := x / (2 * Real.sqrt q)
  have hr₀_pos : 0 < r₀ := by positivity
  rcases hd_dec r₀ hr₀_pos with ⟨C, hC⟩
  have hCnn : 0 ≤ C := by
    have h0 := hC r₀ (by rw [abs_of_pos hr₀_pos])
    have hp : 0 < |r₀| ^ (-b) := Real.rpow_pos_of_pos (abs_pos.mpr hr₀_pos.ne') (-b)
    nlinarith [norm_nonneg (deriv f r₀)]
  have hG_lip : ∀ u ∈ Icc (-δ) δ, ‖G u - G 0‖ ≤
      (a * C * r₀ ^ (-b) * ∑' n : ℤ, |(n : ℝ)| ^ (-b)) * |u| := by
    intro u hu
    have hu_abs : |u| ≤ δ := abs_le.mpr hu
    have hqu : (q : ℝ) * |u| ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hu_abs hq_pos.le
      calc (q : ℝ) * |u| ≤ (q : ℝ) * (1 / (2 * (q : ℝ))) := this
        _ = 1 / 2 := by field_simp [hq_pos.ne']
    have hterm_lip : ∀ n : ℤ,
        ‖χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) -
         χ n * f ((n : ℝ) * x / Real.sqrt q)‖ ≤
        (a * C * r₀ ^ (-b) * |(n : ℝ)| ^ (-b)) * |u| := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [hχ0]
        positivity
      · have hn_ge : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        have ht0 : ((n : ℝ) * x / Real.sqrt q) = (n : ℝ) * (2 * r₀) := by simp only [r₀]; ring
        have htu : (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) = (n : ℝ) * (2 * r₀) + a * u := by
          simp only [r₀, ha_def]; field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hq_pos.le]; ring
        let t₁ := (n : ℝ) * (2 * r₀)
        let t₂ := (n : ℝ) * (2 * r₀) + a * u
        have hseg : ∀ t ∈ uIcc t₁ t₂, |(n : ℝ)| * r₀ ≤ |t| := by
          intro t ht
          have hdist : |t - t₁| ≤ |a * u| := by
            rw [mem_uIcc] at ht
            rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          have hau : |a * u| ≤ r₀ := by
            rw [abs_mul, abs_of_pos ha_pos]
            calc a * |u| = ((q : ℝ) * |u|) * (2 * r₀) := by simp only [r₀, ha_def]; field_simp [hq_pos.ne', hsq_pos.ne']; rw [Real.sq_sqrt hq_pos.le]; ring
              _ ≤ (1 / 2) * (2 * r₀) := mul_le_mul_of_nonneg_right hqu (by positivity)
              _ = r₀ := by ring
          have htri : |t₁| - |t - t₁| ≤ |t| := by
            have := abs_sub_abs_le_abs_sub t₁ (t₁ - t)
            simpa [abs_sub_comm] using this
          have ht1_abs : |t₁| = |(n : ℝ)| * (2 * r₀) := by
            simp only [t₁, abs_mul, abs_of_pos (by positivity : 0 < 2 * r₀)]
          nlinarith
        have hdiff_seg : ∀ t ∈ uIcc t₁ t₂, DifferentiableAt ℝ f t := fun t ht =>
          hf_diff t (by
            have hge := hseg t ht
            intro hz; rw [hz, abs_zero] at hge
            have : 0 < |(n : ℝ)| * r₀ := by positivity
            linarith)
        have hder_seg : ∀ t ∈ uIcc t₁ t₂, ‖deriv f t‖ ≤ C * (r₀ ^ (-b) * |(n : ℝ)| ^ (-b)) := by
          intro t ht
          have hge := hseg t ht
          have hr_ge : r₀ ≤ |t| := le_trans (by nlinarith) hge
          calc ‖deriv f t‖ ≤ C * |t| ^ (-b) := hC t hr_ge
            _ ≤ C * (|(n : ℝ)| * r₀) ^ (-b) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)) hCnn
            _ = C * (r₀ ^ (-b) * |(n : ℝ)| ^ (-b)) := by
                  rw [Real.mul_rpow (abs_nonneg _) hr₀_pos.le]; ring
        have hmvt : ‖f t₂ - f t₁‖ ≤ C * (r₀ ^ (-b) * |(n : ℝ)| ^ (-b)) * ‖t₂ - t₁‖ :=
          (convex_uIcc t₁ t₂).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun t ht => (hdiff_seg t ht).hasDerivAt.hasDerivWithinAt)
            (fun t ht => hder_seg t ht)
            (left_mem_uIcc) (right_mem_uIcc)
        rw [ht0, htu, ← mul_sub, norm_mul]
        calc ‖χ n‖ * ‖f t₂ - f t₁‖
            ≤ 1 * (C * (r₀ ^ (-b) * |(n : ℝ)| ^ (-b)) * ‖t₂ - t₁‖) :=
                mul_le_mul (norm_char_le_one χ n) hmvt (norm_nonneg _) (by norm_num)
          _ = (a * C * r₀ ^ (-b) * |(n : ℝ)| ^ (-b)) * |u| := by
                rw [one_mul, show t₂ - t₁ = a * u by ring, Real.norm_eq_abs, abs_mul, abs_of_pos ha_pos]
                ring
    have hdom_sum : Summable (fun n : ℤ => (a * C * r₀ ^ (-b) * |(n : ℝ)| ^ (-b)) * |u|) :=
      ((Real.summable_abs_int_rpow hb).mul_left (a * C * r₀ ^ (-b))).mul_right |u|
    have hGu_sum : Summable (fun n : ℤ => χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q)) := by
      refine (hsumm_lhs.norm.add hdom_sum).of_norm_bounded fun n => ?_
      have h1 := norm_add_le
        (χ n * f ((n : ℝ) * x / Real.sqrt q))
        (χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) - χ n * f ((n : ℝ) * x / Real.sqrt q))
      simp only [add_sub_cancel] at h1
      exact h1.trans (add_le_add_right (hterm_lip n) _)
    rw [show G u - G 0 = ∑' n : ℤ,
        (χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) - χ n * f ((n : ℝ) * x / Real.sqrt q)) by
      unfold G
      simp only [mul_zero, add_zero]
      exact (hGu_sum.tsum_sub hsumm_lhs).symm]
    calc ‖∑' n : ℤ, _‖
        ≤ ∑' n : ℤ, ‖χ n * f (((n : ℝ) + (q : ℝ) * u) * x / Real.sqrt q) -
            χ n * f ((n : ℝ) * x / Real.sqrt q)‖ :=
            norm_tsum_le_tsum_norm (hdom_sum.of_norm_bounded hterm_lip).norm
      _ ≤ ∑' n : ℤ, (a * C * r₀ ^ (-b) * |(n : ℝ)| ^ (-b)) * |u| :=
            (hdom_sum.of_norm_bounded hterm_lip).norm.tsum_le_tsum hterm_lip hdom_sum
      _ = (a * C * r₀ ^ (-b) * ∑' n : ℤ, |(n : ℝ)| ^ (-b)) * |u| := by
            rw [tsum_mul_right, tsum_mul_left]
  -- Apply Dini + Riemann-Lebesgue
  let h : ℝ → ℂ := I.indicator fun u => (G u - G 0) / (Real.sin (π * u) : ℂ)
  have hh_int : Integrable h volume := by
    let L := a * C * r₀ ^ (-b) * ∑' n : ℤ, |(n : ℝ)| ^ (-b)
    have hLnn : 0 ≤ L := by
      have : 0 ≤ ∑' n : ℤ, |(n : ℝ)| ^ (-b) := tsum_nonneg fun n => Real.rpow_nonneg (abs_nonneg _) _
      positivity
    have hdom : Integrable (fun u : ℝ => I.indicator (fun u =>
        L / 2 + (‖G u‖ + ‖G 0‖) / (2 * δ)) u) volume := by
      have hG1 : Integrable (I.indicator (fun u => ‖G u‖)) volume :=
        (integrable_indicator_iff measurableSet_Ioc).mpr hG_int.norm
      have hc : Integrable (I.indicator (fun _ => L / 2 + ‖G 0‖ / (2 * δ))) volume :=
        (integrable_indicator_iff measurableSet_Ioc).mpr (by
          have : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I, Real.volume_Ioc]⟩
          exact integrable_const _)
      refine (hc.add (hG1.div_const (2 * δ))).congr (ae_of_all _ fun u => ?_)
      by_cases hu : u ∈ I <;> simp [hu]; ring
    refine hdom.mono' ?_ ?_
    · have hmG : AEStronglyMeasurable (fun u => (G u - G 0) / (Real.sin (π * u) : ℂ)) (volume.restrict I) := by
        have hsin_m : Measurable (fun u : ℝ => ((Real.sin (π * u) : ℂ))⁻¹) :=
          ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).measurable).inv
        have hmul : AEStronglyMeasurable (fun u : ℝ => (G u - G 0) * ((Real.sin (π * u) : ℂ))⁻¹)
            (volume.restrict I) :=
          (hG_int.aestronglyMeasurable.sub aestronglyMeasurable_const).mul hsin_m.aestronglyMeasurable
        exact hmul.congr (ae_of_all _ fun u => (div_eq_mul_inv _ _).symm)
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr hmG
    · refine ae_of_all _ fun u => ?_
      by_cases hu : u ∈ I
      · simp only [h, Set.indicator_of_mem hu, norm_div, Complex.norm_real, Real.norm_eq_abs]
        have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨le_of_lt hu.1, hu.2⟩
        have hj := jordan_lower hu_abs
        by_cases h0 : u = 0
        · subst h0; simp; positivity
        · have hsin_pos : 0 < |Real.sin (π * u)| := lt_of_lt_of_le (by positivity) hj
          by_cases hsmall : |u| ≤ δ
          · calc ‖G u - G 0‖ / |Real.sin (π * u)|
                ≤ (L * |u|) / (2 * |u|) :=
                    div_le_div₀ (by positivity) (hG_lip u (abs_le.mp hsmall)) (by positivity) hj
              _ = L / 2 := by field_simp [abs_ne_zero.mpr h0]
              _ ≤ L / 2 + (‖G u‖ + ‖G 0‖) / (2 * δ) := by linarith [show 0 ≤ (‖G u‖ + ‖G 0‖) / (2 * δ) by positivity]
          · push Not at hsmall
            have hsin_ge : 2 * δ ≤ |Real.sin (π * u)| := by linarith
            calc ‖G u - G 0‖ / |Real.sin (π * u)|
                ≤ (‖G u‖ + ‖G 0‖) / (2 * δ) :=
                    div_le_div₀ (by positivity) (norm_sub_le _ _) (by positivity) hsin_ge
              _ ≤ L / 2 + (‖G u‖ + ‖G 0‖) / (2 * δ) := by linarith
      · simp [h, hu]
  have hrl := riemann_lebesgue_sin h hh_int
  have hconv : Tendsto (fun N : ℕ =>
      ∫ u : ℝ in I, G u *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)))
      atTop (𝓝 (G 0)) := by
    have ht := (tendsto_const_nhds (x := G 0)).add hrl
    rw [add_zero] at ht
    refine ht.congr fun N => ?_
    have hD_int : IntegrableOn (fun u : ℝ =>
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))) I volume :=
      (by fun_prop : Continuous fun u : ℝ =>
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hD_bdd : ∃ B : ℝ, ∀ u : ℝ,
        ‖∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))‖ ≤ B := by
      refine ⟨(Finset.Icc (-(N : ℤ)) N).card, fun u => ?_⟩
      calc ‖∑ m ∈ Finset.Icc (-(N : ℤ)) N, _‖
          ≤ ∑ m ∈ Finset.Icc (-(N : ℤ)) N, ‖Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))‖ :=
              norm_sum_le _ _
        _ = ∑ _m ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℝ) := Finset.sum_congr rfl fun m _ => by
              rw [show -2 * π * Complex.I * ((m : ℝ) * u) =
                ((-(2 * π * ((m : ℝ) * u)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
        _ = (Finset.Icc (-(N : ℤ)) N).card := by simp
    rcases hD_bdd with ⟨B, hB⟩
    have hGD_int : IntegrableOn (fun u : ℝ =>
        G u * ∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))) I volume :=
      (hG_int.norm.mul_const B).mono'
        (hG_int.aestronglyMeasurable.mul hD_int.aestronglyMeasurable)
        (ae_of_all _ fun u => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB u) (norm_nonneg _))
    have hsub : ∫ u : ℝ in I, (G u - G 0) *
          ∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) =
        (∫ u : ℝ in I, G u *
          ∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))) - G 0 := by
      have hconst := hD_int.const_mul (G 0)
      let D : ℝ → ℂ := fun u =>
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))
      calc ∫ u : ℝ in I, (G u - G 0) * D u
          = ∫ u : ℝ in I, (G u * D u - G 0 * D u) := by
              refine setIntegral_congr_fun measurableSet_Ioc fun u _ => sub_mul _ _ _
        _ = (∫ u : ℝ in I, G u * D u) - G 0 * ∫ u : ℝ in I, D u := by
              rw [integral_sub hGD_int hconst, integral_const_mul]
        _ = (∫ u : ℝ in I, G u * D u) - G 0 := by
              rw [show ∫ u : ℝ in I, D u = 1 from integral_dirichlet_kernel N, mul_one]
    have hsin_eq : ∫ u : ℝ, h u * (Real.sin ((2 * N + 1 : ℝ) * π * u) : ℂ) =
        ∫ u : ℝ in I, (G u - G 0) *
          ∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) := by
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne0 : ∀ᵐ u : ℝ, u ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hne0] with u hu0
      by_cases hu : u ∈ I
      · have hu' : u ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := hu
        have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨le_of_lt hu'.1, hu'.2⟩
        have hsin_ne : Real.sin (π * u) ≠ 0 := by
          intro hz
          have hj := jordan_lower hu_abs
          rw [hz, abs_zero] at hj
          have : 0 < 2 * |u| := by positivity
          linarith
        rw [Set.indicator_of_mem hu', dirichlet_kernel_sum N hsin_ne]
        simp only [h, Set.indicator_of_mem hu]
        push_cast; ring
      · have hu' : u ∉ Ioc (-(1 / 2 : ℝ)) (1 / 2) := hu
        rw [Set.indicator_of_notMem hu']
        simp only [h, Set.indicator_of_notMem hu, zero_mul]
    rw [hsin_eq, hsub]
    ring
  refine ⟨hsumm_lhs, ?_⟩
  rw [← hG0]
  refine hconv.congr fun N => ?_
  have h1 : ∀ u : ℝ, G u *
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N, G u * Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)) :=
    fun u => Finset.mul_sum _ _ _
  simp_rw [h1]
  have hG_exp_int : ∀ m : ℤ,
      IntegrableOn (fun u : ℝ => G u * Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))) I volume := by
    intro m
    have hc_e : Continuous (fun u : ℝ => Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (continuous_const.mul Complex.continuous_ofReal))
    refine hG_int.norm.mono' (hG_int.aestronglyMeasurable.mul hc_e.aestronglyMeasurable) ?_
    refine ae_of_all _ fun u => ?_
    rw [norm_mul, show -2 * π * Complex.I * ((m : ℝ) * u) =
      ((-(2 * π * ((m : ℝ) * u)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [integral_finsetSum (f := fun (m : ℤ) (u : ℝ) => G u * Complex.exp (-2 * π * Complex.I * ((m : ℝ) * u)))
    _ fun m _ => hG_exp_int m]
  simp_rw [hcoeff]
  rw [← Finset.mul_sum]

/-! ### 5. Explicit example `f(t) = |t|^{-α} exp(-c t²)` (`0 < α < 1`, `c > 0`) -/

lemma twisted_poisson_power_gauss {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {x α c : ℝ} (hx : 0 < x) (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    let f : ℝ → ℂ := fun t => ((|t| ^ (-α) * Real.exp (-c * t ^ 2) : ℝ) : ℂ)
    Summable (fun n : ℤ => χ n * f (n * x / Real.sqrt q)) ∧
    Tendsto
      (fun N : ℕ => (rootNumber χ / (x : ℂ)) *
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N, χ⁻¹ m * 𝓕 f (m / (x * Real.sqrt q)))
      atTop (𝓝 (∑' n : ℤ, χ n * f (n * x / Real.sqrt q))) := by
  let g : ℝ → ℝ := fun t => |t| ^ (-α) * Real.exp (-c * t ^ 2)
  let f : ℝ → ℂ := fun t => (g t : ℂ)
  have hpos_int : IntegrableOn g (Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn g (Ioc (0 : ℝ) 1) volume := by
      have hp : IntegrableOn (fun t : ℝ => t ^ (-α)) (Ioc (0 : ℝ) 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α)).1
      refine hp.mono' ?_ ?_
      · exact (((continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht.1)) :
              ContinuousOn (fun t : ℝ => t ^ (-α)) (Ioc (0 : ℝ) 1)).congr
            (fun t ht => by simp [abs_of_pos ht.1]))
          |>.mul (by fun_prop) |>.aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg t) _)
          (Real.exp_pos _).le), abs_of_pos ht.1]
        have hexp : Real.exp (-c * t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) hexp
    have h2 : IntegrableOn g (Ioi (1 : ℝ)) volume := by
      have he : IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Ioi (1 : ℝ)) volume :=
        integrableOn_exp_mul_Ioi (by linarith : -c < 0) 1
      refine he.mono' ?_ ?_
      · exact (((continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt (lt_trans zero_lt_one (mem_Ioi.mp ht)))) :
              ContinuousOn (fun t : ℝ => t ^ (-α)) (Ioi (1 : ℝ))).congr
            (fun t ht => by rw [abs_of_pos (lt_trans zero_lt_one (mem_Ioi.mp ht)), id_eq]))
          |>.mul (by fun_prop) |>.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : 1 < t := ht
        have ht0 : 0 < t := by linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg t) _)
          (Real.exp_pos _).le), abs_of_pos ht0]
        have hr : t ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
        have hexp : Real.exp (-c * t ^ 2) ≤ Real.exp (-c * t) :=
          Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (show t ≤ t ^ 2 by nlinarith) hc.le])
        calc t ^ (-α) * Real.exp (-c * t ^ 2)
            ≤ 1 * Real.exp (-c * t) := mul_le_mul hr hexp (Real.exp_pos _).le (by norm_num)
          _ = Real.exp (-c * t) := one_mul _
    rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm]
    exact h1.union h2
  have hg_int : Integrable g volume := by
    have hneg : IntegrableOn g (Iio (0 : ℝ)) volume := by
      have h := hpos_int.comp_neg
      rw [show (-Ioi (0 : ℝ)) = Iio 0 by ext t; simp] at h
      exact IntegrableOn.congr_fun h (fun t _ => by simp [g]) measurableSet_Iio
    have h0 : IntegrableOn g {0} volume :=
      (integrableOn_singleton (x := (0 : ℝ)) (hx := by simp) (hfx := by simp))
    rw [← integrableOn_univ, show (univ : Set ℝ) = Iio 0 ∪ ({0} ∪ Ioi 0) by
      ext t; simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, true_iff]
      exact lt_trichotomy t 0]
    exact hneg.union (h0.union hpos_int)
  have hf_int : Integrable f volume := hg_int.ofReal
  have hg_hasDeriv : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt g ((-α * |t| ^ (-α - 1) * (if 0 < t then 1 else -1) - 2 * c * t * |t| ^ (-α)) *
        Real.exp (-c * t ^ 2)) t := by
    intro t ht
    have habs_d : HasDerivAt (fun s : ℝ => |s|) (if 0 < t then 1 else -1) t := by
      rcases lt_or_gt_of_ne ht with hn | hp
      · rw [if_neg (not_lt_of_gt hn)]
        have hev : (fun s : ℝ => |s|) =ᶠ[𝓝 t] fun s => -s := by
          filter_upwards [Iio_mem_nhds hn] with s hs; exact abs_of_neg hs
        exact (hasDerivAt_id t).neg.congr_of_eventuallyEq hev
      · rw [if_pos hp]
        have hev : (fun s : ℝ => |s|) =ᶠ[𝓝 t] fun s => s := by
          filter_upwards [Ioi_mem_nhds hp] with s hs; exact abs_of_pos hs
        exact (hasDerivAt_id t).congr_of_eventuallyEq hev
    have hpow : HasDerivAt (fun s : ℝ => |s| ^ (-α))
        ((-α) * |t| ^ (-α - 1) * (if 0 < t then 1 else -1)) t := by
      exact (Real.hasDerivAt_rpow_const (Or.inl (abs_ne_zero.mpr ht))).comp t habs_d
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-c * s ^ 2))
        (Real.exp (-c * t ^ 2) * (-2 * c * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -c * s ^ 2) (-2 * c * t) t := by
        exact ((hasDerivAt_pow 2 t).const_mul (-c)).congr_deriv (by norm_num; ring)
      exact (Real.hasDerivAt_exp _).comp t hlin
    exact (hpow.mul hexp).congr_deriv (by ring)
  have hf_diff : ∀ t : ℝ, t ≠ 0 → DifferentiableAt ℝ f t :=
    fun t ht => (hg_hasDeriv t ht).ofReal_comp.differentiableAt
  have hexp_bound : ∀ k : ℕ, ∀ t : ℝ, |t| ^ (2 * k) * Real.exp (-c * t ^ 2) ≤ (k.factorial : ℝ) / c ^ k := by
    intro k t
    have hnn : 0 ≤ c * t ^ 2 := by positivity
    have hle := Real.pow_div_factorial_le_exp (c * t ^ 2) hnn k
    have hfac_pos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hck_pos : (0 : ℝ) < c ^ k := by positivity
    have hpow_eq : (c * t ^ 2) ^ k = c ^ k * |t| ^ (2 * k) := by
      rw [mul_pow, ← sq_abs t, ← pow_mul]
    rw [hpow_eq] at hle
    rw [show -c * t ^ 2 = -(c * t ^ 2) by ring, Real.exp_neg]
    by_cases h0 : |t| ^ (2 * k) = 0
    · rw [h0, zero_mul]; positivity
    · have hp : 0 < c ^ k * |t| ^ (2 * k) / k.factorial := by positivity
      calc |t| ^ (2 * k) * (Real.exp (c * t ^ 2))⁻¹
          ≤ |t| ^ (2 * k) * (c ^ k * |t| ^ (2 * k) / k.factorial)⁻¹ := by
              gcongr
        _ = (k.factorial : ℝ) / c ^ k := by
              field_simp [h0, hfac_pos.ne', hck_pos.ne']
  have hf_dec : f =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-(2 : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1 / c, ?_⟩
    rw [cocompact_eq_atBot_atTop]
    refine Filter.eventually_sup.mpr ⟨?_, ?_⟩
    · filter_upwards [Filter.Iic_mem_atBot (-1 : ℝ)] with t ht
      rw [Set.mem_Iic] at ht
      have hge : 1 ≤ |t| := by rw [abs_of_nonpos (by linarith)]; linarith
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.exp_pos _).le), Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.rpow_neg (abs_nonneg _) 2, Real.rpow_two]
      have h1 : |t| ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hge (by linarith)
      have hb := hexp_bound 1 t
      simp only [mul_one, Nat.factorial_one, Nat.cast_one, pow_one] at hb
      have : |t| ^ 2 * (|t| ^ (-α) * Real.exp (-c * t ^ 2)) ≤ 1 / c := by
        calc |t| ^ 2 * (|t| ^ (-α) * Real.exp (-c * t ^ 2))
            ≤ |t| ^ 2 * (1 * Real.exp (-c * t ^ 2)) := by gcongr
          _ = |t| ^ 2 * Real.exp (-c * t ^ 2) := by ring
          _ ≤ 1 / c := hb
      have hp : 0 < |t| ^ 2 := by positivity
      calc |t| ^ (-α) * Real.exp (-c * t ^ 2)
          ≤ (1 / c) / |t| ^ 2 := (le_div_iff₀ hp).mpr (by linarith)
        _ = 1 / c * (|t| ^ 2)⁻¹ := by ring
    · filter_upwards [Filter.Ici_mem_atTop (1 : ℝ)] with t ht
      rw [Set.mem_Ici] at ht
      have hge : 1 ≤ |t| := by rw [abs_of_nonneg (by linarith)]; exact ht
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.exp_pos _).le), Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.rpow_neg (abs_nonneg _) 2, Real.rpow_two]
      have h1 : |t| ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hge (by linarith)
      have hb := hexp_bound 1 t
      simp only [mul_one, Nat.factorial_one, Nat.cast_one, pow_one] at hb
      have hp : 0 < |t| ^ 2 := by positivity
      have : |t| ^ 2 * (|t| ^ (-α) * Real.exp (-c * t ^ 2)) ≤ 1 / c := by
        calc |t| ^ 2 * (|t| ^ (-α) * Real.exp (-c * t ^ 2))
            ≤ |t| ^ 2 * (1 * Real.exp (-c * t ^ 2)) := by gcongr
          _ = |t| ^ 2 * Real.exp (-c * t ^ 2) := by ring
          _ ≤ 1 / c := hb
      calc |t| ^ (-α) * Real.exp (-c * t ^ 2)
          ≤ (1 / c) / |t| ^ 2 := (le_div_iff₀ hp).mpr (by linarith)
        _ = 1 / c * (|t| ^ 2)⁻¹ := by ring
  have hd_dec : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ t : ℝ, r ≤ |t| → ‖deriv f t‖ ≤ C * |t| ^ (-(2 : ℝ)) := by
    intro r hr
    let C := 2 * (α * r ^ (-α - 1) + 2 * c * r ^ (-α)) * (1 / c + 2 / c ^ 2)
    refine ⟨C, fun t ht => ?_⟩
    have ht_ne : t ≠ 0 := by intro hz; rw [hz, abs_zero] at ht; linarith
    have hd_eq : deriv f t =
        (((-α * |t| ^ (-α - 1) * (if 0 < t then 1 else -1) - 2 * c * t * |t| ^ (-α)) *
          Real.exp (-c * t ^ 2) : ℝ) : ℂ) :=
      ((hg_hasDeriv t ht_ne).ofReal_comp).deriv
    rw [hd_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      show |t| ^ (-((2 : ℕ) : ℝ)) = (|t| ^ 2)⁻¹ by rw [Real.rpow_neg (abs_nonneg _), Real.rpow_natCast]]
    have hpow1 : |t| ^ (-α - 1) ≤ r ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos hr ht (by linarith)
    have hpow2 : |t| ^ (-α) ≤ r ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hr ht (by linarith)
    have hsign : |if 0 < t then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
    have hlin : |-α * |t| ^ (-α - 1) * (if 0 < t then 1 else -1) - 2 * c * t * |t| ^ (-α)| ≤
        (α * r ^ (-α - 1) + 2 * c * r ^ (-α)) * (1 + |t|) := by
      calc _ ≤ |-α * |t| ^ (-α - 1) * (if 0 < t then 1 else -1)| + |2 * c * t * |t| ^ (-α)| :=
              abs_sub _ _
        _ = α * |t| ^ (-α - 1) + 2 * c * |t| * |t| ^ (-α) := by
              simp only [abs_mul, abs_neg, abs_of_pos hα0, hsign, mul_one,
                abs_of_pos (by positivity : 0 < 2 * c),
                abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
        _ ≤ α * r ^ (-α - 1) + 2 * c * r ^ (-α) * |t| := by
              have h1 := mul_le_mul_of_nonneg_left hpow1 hα0.le
              have h2 : 2 * c * |t| * |t| ^ (-α) ≤ 2 * c * r ^ (-α) * |t| := by
                have := mul_le_mul_of_nonneg_left hpow2 (by positivity : 0 ≤ 2 * c * |t|)
                linarith
              linarith
        _ ≤ (α * r ^ (-α - 1) + 2 * c * r ^ (-α)) * (1 + |t|) := by
              have h1 : 0 ≤ α * r ^ (-α - 1) := by positivity
              have h2 : 0 ≤ 2 * c * r ^ (-α) := by positivity
              nlinarith [abs_nonneg t]
    have hb1 := hexp_bound 1 t
    simp only [mul_one, Nat.factorial_one, Nat.cast_one, pow_one] at hb1
    have hb2 := hexp_bound 2 t
    simp only [show (2 : ℕ) * 2 = 4 by norm_num, Nat.factorial_two, Nat.cast_ofNat] at hb2
    have ht3 : |t| ^ 3 * Real.exp (-c * t ^ 2) ≤ 1 / c + 2 / c ^ 2 := by
      by_cases h1 : |t| ≤ 1
      · have hle : |t| ^ 3 ≤ |t| ^ 2 := by nlinarith [abs_nonneg t]
        have : |t| ^ 3 * Real.exp (-c * t ^ 2) ≤ |t| ^ 2 * Real.exp (-c * t ^ 2) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        linarith [show 0 ≤ 2 / c ^ 2 by positivity]
      · push Not at h1
        have hle : |t| ^ 3 ≤ |t| ^ 4 := by have := mul_le_mul_of_nonneg_left h1.le (pow_nonneg (abs_nonneg t) 3); linarith
        have : |t| ^ 3 * Real.exp (-c * t ^ 2) ≤ |t| ^ 4 * Real.exp (-c * t ^ 2) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        linarith [show 0 ≤ 1 / c by positivity]
    have hp : 0 < |t| ^ 2 := by positivity
    have hmain_b : |t| ^ 2 * (|-α * |t| ^ (-α - 1) * (if 0 < t then 1 else -1) - 2 * c * t * |t| ^ (-α)| *
        Real.exp (-c * t ^ 2)) ≤ C := by
      have := mul_le_mul_of_nonneg_right hlin (mul_nonneg (sq_nonneg |t|) (Real.exp_pos (-c * t ^ 2)).le)
      have hc0 : 0 ≤ α * r ^ (-α - 1) + 2 * c * r ^ (-α) := by positivity
      calc |t| ^ 2 * (|-α * |t| ^ (-α - 1) * (if 0 < t then 1 else -1) - 2 * c * t * |t| ^ (-α)| *
              Real.exp (-c * t ^ 2))
            ≤ (α * r ^ (-α - 1) + 2 * c * r ^ (-α)) *
              (|t| ^ 2 * Real.exp (-c * t ^ 2) + |t| ^ 3 * Real.exp (-c * t ^ 2)) := by linarith
        _ ≤ (α * r ^ (-α - 1) + 2 * c * r ^ (-α)) * (1 / c + (1 / c + 2 / c ^ 2)) :=
              mul_le_mul_of_nonneg_left (add_le_add hb1 ht3) hc0
        _ ≤ C := by
              simp only [C]
              have : 0 ≤ 2 / c ^ 2 := by positivity
              nlinarith
    calc |-α * |t| ^ (-α - 1) * (if 0 < t then 1 else -1) - 2 * c * t * |t| ^ (-α)| *
            Real.exp (-c * t ^ 2)
        ≤ C / |t| ^ 2 := (le_div_iff₀ hp).mpr (by linarith)
      _ = C * (|t| ^ 2)⁻¹ := by ring
  exact twisted_poisson_singular hq χ hχ hx f hf_int hf_diff 2 (by norm_num) hf_dec hd_dec

end OMA.P_mo_196186_c2

theorem OMA.solution : type_of% @OMA.S_mo_196186_c2.main :=
  ⟨fun f hc b hb hf hFf => by simpa using Real.tsum_eq_tsum_fourier_of_rpow_decay hc hb hf hFf 0,
   fun _ _ χ hχ => OMA.P_mo_196186_c2.rootNumber_props χ hχ,
   fun _ _ χ hχ _ hx f hc _ hb hf hFf =>
     OMA.P_mo_196186_c2.twisted_poisson_rpow χ hχ hx f hc hb hf hFf,
   fun _ _ hq χ hχ _ hx f hf_int hf_diff ⟨b, hb, hf_dec, hd_dec⟩ =>
     OMA.P_mo_196186_c2.twisted_poisson_singular hq χ hχ hx f hf_int hf_diff b hb hf_dec hd_dec,
   fun _ _ hq χ hχ _ α c hx hα0 hα1 hc =>
     OMA.P_mo_196186_c2.twisted_poisson_power_gauss hq χ hχ hx hα0 hα1 hc,
   fun _ _ hq χ hχ x hx => by
     simpa using @OMA.P_mo_196186_c2.twisted_poisson_power_gauss _ _ hq χ hχ x (1 / 2) 1 hx
       (by norm_num) (by norm_num) (by norm_num)⟩
