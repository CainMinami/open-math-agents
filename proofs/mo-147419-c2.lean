import OMAStatements.S_mo_147419_c2
import Mathlib

/- Adapted Gaussian integration and sign symmetry from mo-147419, @DanielSiwecki. -/

namespace P6M147419

open MeasureTheory ProbabilityTheory Real

theorem radial (s : ℝ) (hs : 0 < s) (m : ℕ) :
    ∫ p in polarCoord.target, p.1 • ((2 * π * s)⁻¹ * (p.1 ^ 2) ^ m * rexp (-(p.1 ^ 2) / (2 * s)))
      = (m.factorial : ℝ) * (2 * s) ^ m := by
  have hcongr : ∀ p ∈ polarCoord.target,
      p.1 • ((2 * π * s)⁻¹ * (p.1 ^ 2) ^ m * rexp (-(p.1 ^ 2) / (2 * s)))
        = (2 * π * s)⁻¹ * (p.1 ^ ((2 * m + 1 : ℕ) : ℝ) * rexp (-(1 / (2 * s)) * p.1 ^ (2 : ℝ))) := by
    intro p hp
    have h1 : 0 < p.1 := hp.1
    rw [Real.rpow_natCast, Real.rpow_two]
    simp only [smul_eq_mul]
    have : -(p.1 ^ 2) / (2 * s) = -(1 / (2 * s)) * p.1 ^ 2 := by ring
    rw [this, ← pow_mul, pow_succ]
    ring
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr]
  rw [integral_const_mul]
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hprod := integral_prod_mul (μ := volume.restrict (Set.Ioi (0:ℝ)))
    (ν := volume.restrict (Set.Ioo (-π) π))
    (fun r : ℝ => r ^ ((2 * m + 1 : ℕ) : ℝ) * rexp (-(1 / (2 * s)) * r ^ (2 : ℝ)))
    (fun _ : ℝ => (1 : ℝ))
  simp only [mul_one] at hprod
  rw [hprod]
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num)
    (by have := (Nat.cast_nonneg (α := ℝ) (2 * m + 1)); linarith) (by positivity)]
  have hvol : (∫ _ in Set.Ioo (-π) π, (1 : ℝ)) = 2 * π := by
    simp [Measure.real_def, Real.volume_Ioo, Real.pi_pos.le]
    ring
  rw [hvol]
  have hq : (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 := by push_cast; ring
  rw [hq, Real.Gamma_nat_eq_factorial]
  have hb : (1 / (2 * s)) ^ (-((m : ℝ) + 1)) = (2 * s) ^ (m + 1) := by
    rw [Real.rpow_neg (by positivity), one_div, Real.inv_rpow (by positivity), inv_inv,
      show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hb' : (1 / (2 * s)) ^ (-(((2 * m + 1 : ℕ) : ℝ) + 1) / 2) = (2 * s) ^ (m + 1) := by
    rw [neg_div, hq]; exact hb
  rw [hb']
  rw [pow_succ]
  field_simp

theorem moment2 (s : NNReal) (hs : s ≠ 0) (m : ℕ) :
    ∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) ^ m ∂((gaussianReal 0 s).prod (gaussianReal 0 s))
      = (m.factorial : ℝ) * (2 * (s : ℝ)) ^ m := by
  have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (fun h => hs (NNReal.coe_eq_zero.1 h.symm))
  rw [gaussianReal_of_var_ne_zero 0 hs,
    prod_withDensity (measurable_gaussianPDF 0 s) (measurable_gaussianPDF 0 s),
    ← Measure.volume_eq_prod]
  have hmeas : Measurable (fun z : ℝ × ℝ => gaussianPDF 0 s z.1 * gaussianPDF 0 s z.2) :=
    ((measurable_gaussianPDF 0 s).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 s).comp measurable_snd)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ (fun z => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top))]
  rw [← integral_comp_polarCoord_symm, ← radial (s : ℝ) hs' m]
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet (fun p _ => ?_)
  simp only [polarCoord_symm_apply, ENNReal.toReal_mul, toReal_gaussianPDF, gaussianPDFReal,
    sub_zero, smul_eq_mul]
  have hc : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
    nlinarith [sin_sq_add_cos_sq p.2]
  rw [hc]
  have hsq : (√(2 * π * (s : ℝ)))⁻¹ * (√(2 * π * (s : ℝ)))⁻¹ = (2 * π * (s : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have he : rexp (-(p.1 * cos p.2) ^ 2 / (2 * (s : ℝ))) * rexp (-(p.1 * sin p.2) ^ 2 / (2 * (s : ℝ)))
      = rexp (-(p.1 ^ 2) / (2 * (s : ℝ))) := by
    rw [← Real.exp_add, ← hc]
    congr 1
    ring
  calc p.1 * ((√(2 * π * ↑s))⁻¹ * rexp (-(p.1 * cos p.2) ^ 2 / (2 * ↑s)) *
        ((√(2 * π * ↑s))⁻¹ * rexp (-(p.1 * sin p.2) ^ 2 / (2 * ↑s))) * (p.1 ^ 2) ^ m)
      = p.1 * (((√(2 * π * (s : ℝ)))⁻¹ * (√(2 * π * (s : ℝ)))⁻¹) *
        (rexp (-(p.1 * cos p.2) ^ 2 / (2 * (s : ℝ))) * rexp (-(p.1 * sin p.2) ^ 2 / (2 * (s : ℝ))))
        * (p.1 ^ 2) ^ m) := by ring
    _ = _ := by rw [hsq, he]; ring


theorem moment_all (s : NNReal) (m : ℕ) :
    ∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) ^ m ∂((gaussianReal 0 s).prod (gaussianReal 0 s))
      = (m.factorial : ℝ) * (2 * (s : ℝ)) ^ m := by
  by_cases hs : s = 0
  · subst hs
    rw [gaussianReal_zero_var, Measure.dirac_prod_dirac, integral_dirac]
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · simp [zero_pow (Nat.pos_iff_ne_zero.1 h)]
  · exact moment2 s hs m

theorem integrable_block (s : NNReal) (m : ℕ) :
    Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) ^ m)
      ((gaussianReal 0 s).prod (gaussianReal 0 s)) := by
  by_cases hs : s = 0
  · subst hs
    rw [gaussianReal_zero_var, Measure.dirac_prod_dirac]
    exact integrable_dirac (by simp)
  · apply Integrable.of_integral_ne_zero
    rw [moment2 s hs m]
    have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (fun h => hs (NNReal.coe_eq_zero.1 h.symm))
    positivity

noncomputable def blockMap (d : ℕ) [NeZero d] : (ZMod d → ℝ × ℝ) → (ZMod d × Fin 2 → ℝ) :=
  fun w p => if p.2 = 0 then (w p.1).1 else (w p.1).2

theorem measurable_blockMap (d : ℕ) [NeZero d] : Measurable (blockMap d) := by
  apply measurable_pi_lambda
  intro p
  by_cases h : p.2 = 0
  · simp only [blockMap, h, if_true]
    exact measurable_fst.comp (measurable_pi_apply _)
  · simp only [blockMap, h, if_false]
    exact measurable_snd.comp (measurable_pi_apply _)

theorem map_blockMap (d : ℕ) [NeZero d] (s : NNReal) :
    (Measure.pi (fun _ : ZMod d => (gaussianReal 0 s).prod (gaussianReal 0 s))).map (blockMap d)
      = Measure.pi (fun _ : ZMod d × Fin 2 => gaussianReal 0 s) := by
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply (measurable_blockMap d) (MeasurableSet.univ_pi hS)]
  have : blockMap d ⁻¹' (Set.univ.pi S) = Set.univ.pi (fun l => S (l, 0) ×ˢ S (l, 1)) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, blockMap, Prod.forall,
      Fin.forall_fin_two]
    simp
  rw [this, Measure.pi_pi]
  simp only [Measure.prod_prod]
  rw [Fintype.prod_prod_type]
  simp [Fin.prod_univ_two]

theorem block_integral (d : ℕ) [NeZero d] (v : NNReal) (mm : ZMod d → ℕ) :
    ∫ x, (∏ l, (x (l, 0) ^ 2 + x (l, 1) ^ 2) ^ mm l) ∂(OMA.S_mo_147419_c2.sampleMeasure d v)
      = ∏ l, ((mm l).factorial * (v : ℝ) ^ mm l) := by
  unfold OMA.S_mo_147419_c2.sampleMeasure
  rw [← map_blockMap d (v / 2), integral_map (measurable_blockMap d).aemeasurable
    (by fun_prop)]
  have : ∀ w : ZMod d → ℝ × ℝ, (∏ l, (blockMap d w (l, 0) ^ 2 + blockMap d w (l, 1) ^ 2) ^ mm l)
      = ∏ l, ((fun l (p : ℝ × ℝ) => (p.1 ^ 2 + p.2 ^ 2) ^ mm l) l (w l)) := by
    intro w
    simp [blockMap]
  simp_rw [this]
  have h := integral_fintype_prod_eq_prod (f := fun l (p : ℝ × ℝ) => (p.1 ^ 2 + p.2 ^ 2) ^ mm l)
    (μ := fun _ : ZMod d => (gaussianReal 0 (v / 2)).prod (gaussianReal 0 (v / 2)))
  try simp only at h
  rw [h]
  refine Finset.prod_congr rfl (fun l _ => ?_)
  rw [moment_all]
  congr 2
  push_cast
  ring

theorem block_integrable (d : ℕ) [NeZero d] (v : NNReal) (mm : ZMod d → ℕ) :
    Integrable (fun x => (∏ l, (x (l, 0) ^ 2 + x (l, 1) ^ 2) ^ mm l))
      (OMA.S_mo_147419_c2.sampleMeasure d v) := by
  unfold OMA.S_mo_147419_c2.sampleMeasure
  rw [← map_blockMap d (v / 2), integrable_map_measure (by fun_prop)
    (measurable_blockMap d).aemeasurable]
  have : (fun x : ZMod d × Fin 2 → ℝ => (∏ l, (x (l, 0) ^ 2 + x (l, 1) ^ 2) ^ mm l)) ∘ blockMap d
      = fun w => ∏ l, ((fun l (p : ℝ × ℝ) => (p.1 ^ 2 + p.2 ^ 2) ^ mm l) l (w l)) := by
    ext w
    simp [blockMap]
  rw [this]
  exact Integrable.fintype_prod (fun l => integrable_block (v / 2) (mm l))

theorem z_eq (d : ℕ) [NeZero d] (x : OMA.S_mo_147419_c2.Samples d) (l : ZMod d) :
    OMA.S_mo_147419_c2.z d x l = (x (l, 0) : ℂ) + (x (l, 1) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [OMA.S_mo_147419_c2.z]

theorem conj_pow {d : ℕ} [NeZero d] (D M : Matrix (ZMod d) (ZMod d) ℂ) (hD : D * D = 1) (k : ℕ) :
    (D * M * D) ^ k = D * M ^ k * D := by
  induction k with
  | zero => simp [hD]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc D * M ^ k * D * (D * M * D) = D * M ^ k * (D * D) * M * D := by
          simp only [Matrix.mul_assoc]
      _ = D * (M ^ k * M) * D := by rw [hD]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem continuous_entry (d k : ℕ) [NeZero d] (T : Matrix (ZMod d) (ZMod d) ℂ) (i j : ZMod d) :
    Continuous (fun x : OMA.S_mo_147419_c2.Samples d =>
      ((OMA.S_mo_147419_c2.scaled d T x) ^ k) i j) := by
  have hz : ∀ l, Continuous (fun x : OMA.S_mo_147419_c2.Samples d => OMA.S_mo_147419_c2.z d x l) := by
    intro l
    simp_rw [z_eq]
    fun_prop
  have hs : Continuous (fun x : OMA.S_mo_147419_c2.Samples d => OMA.S_mo_147419_c2.scaled d T x) := by
    apply continuous_pi; intro a
    apply continuous_pi; intro b
    simp only [OMA.S_mo_147419_c2.scaled]
    exact ((continuous_star.comp (hz a)).mul continuous_const).mul (hz b)
  exact (continuous_apply j).comp ((continuous_apply i).comp (hs.pow k))

theorem offdiag (d k : ℕ) [NeZero d] (T : Matrix (ZMod d) (ZMod d) ℂ) (v : NNReal) (i j : ZMod d)
    (hij : i ≠ j) :
    MeasureTheory.integral (OMA.S_mo_147419_c2.sampleMeasure d v)
      (fun x => ((OMA.S_mo_147419_c2.scaled d T x) ^ k) i j) = 0 := by
  classical
  let f : ZMod d × Fin 2 → ℝ → ℝ := fun p => if p.1 = j then (fun y : ℝ => -y) else id
  let σ : OMA.S_mo_147419_c2.Samples d → OMA.S_mo_147419_c2.Samples d := fun a p => f p (a p)
  have hneg : MeasurePreserving (fun y : ℝ => -y) (gaussianReal 0 (v / 2)) (gaussianReal 0 (v / 2)) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  have hpi : MeasurePreserving σ (OMA.S_mo_147419_c2.sampleMeasure d v)
      (OMA.S_mo_147419_c2.sampleMeasure d v) := by
    apply measurePreserving_pi
    intro p
    by_cases hp : p.1 = j
    · simp only [f, hp, if_true]; exact hneg
    · simp only [f, hp, if_false]; exact MeasurePreserving.id _
  set F := fun x : OMA.S_mo_147419_c2.Samples d => ((OMA.S_mo_147419_c2.scaled d T x) ^ k) i j with hF
  have hcont := continuous_entry d k T i j
  have hmap : MeasureTheory.integral (OMA.S_mo_147419_c2.sampleMeasure d v) F
      = MeasureTheory.integral (OMA.S_mo_147419_c2.sampleMeasure d v) (fun x => F (σ x)) := by
    conv_lhs => rw [← hpi.map_eq]
    rw [integral_map hpi.measurable.aemeasurable hcont.aestronglyMeasurable]
  let ε : ZMod d → ℂ := fun l => if l = j then -1 else 1
  have hD : Matrix.diagonal ε * Matrix.diagonal ε = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext l; simp only [ε]; split_ifs <;> simp
  have hsc : ∀ x, OMA.S_mo_147419_c2.scaled d T (σ x)
      = Matrix.diagonal ε * OMA.S_mo_147419_c2.scaled d T x * Matrix.diagonal ε := by
    intro x
    ext a b
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, OMA.S_mo_147419_c2.scaled, ε]
    have hza : ∀ l, OMA.S_mo_147419_c2.z d (σ x) l
        = (if l = j then -1 else 1) * OMA.S_mo_147419_c2.z d x l := by
      intro l
      by_cases hl : l = j
      · simp only [hl, if_true]
        apply Complex.ext <;> simp [OMA.S_mo_147419_c2.z, σ, f]
      · simp only [hl, if_false, one_mul]
        apply Complex.ext <;> simp [OMA.S_mo_147419_c2.z, σ, f, hl]
    rw [hza a, hza b]
    split_ifs <;> simp
  have hFσ : ∀ x, F (σ x) = - F x := by
    intro x
    simp only [hF, hsc x]
    rw [conj_pow _ _ hD k]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, ε, if_neg hij]
    simp
  simp_rw [hFσ, integral_neg] at hmap
  have := hmap
  rw [eq_neg_iff_add_eq_zero, ← two_mul] at this
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

open OMA.S_mo_147419_c2 MvPolynomial ZMod AddChar

variable {d : ℕ} [NeZero d]

theorem fourier_product (w : ZMod d → ℂ) :
    fourierBasis d * Matrix.diagonal w * fourierInverse d =
      Matrix.of (fun i j => (𝓕⁻ w) (i - j)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply, invDFT_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.mul_diagonal, smul_eq_mul]
  change stdAddChar (i*r) * w r * ((d : ℂ)⁻¹ * stdAddChar (-(j*r))) = _
  rw [show r * (i - j) = i*r + -(j*r) by ring, map_add_eq_mul]
  ring

theorem fourier_one : fourierBasis d * fourierInverse d = 1 := by
  have h := fourier_product (fun _ : ZMod d => (1 : ℂ))
  rw [Matrix.diagonal_one, Matrix.mul_one] at h
  rw [h]
  ext i j
  rw [Matrix.one_apply, Matrix.of_apply, invDFT_apply, smul_eq_mul]
  simp only [smul_eq_mul, mul_one, mul_comm _ (i - j)]
  by_cases hij : i = j
  · simp [hij, ZMod.card, NeZero.ne d]
  · rw [if_neg hij, show ∑ r : ZMod d, stdAddChar ((i-j)*r) = 0 from
      sum_eq_zero_of_ne_one (isPrimitive_stdAddChar d (sub_ne_zero.mpr hij)), mul_zero]

theorem fourier_pow (c u : ZMod d → ℂ) (k : ℕ) :
    fourierBasis d *
      (Matrix.diagonal (𝓕 c) * fourierInverse d * Matrix.diagonal u * fourierBasis d) ^ k *
      fourierInverse d =
    (Matrix.of (fun i j => c (i-j)) * Matrix.diagonal u) ^ k := by
  induction k with
  | zero => simp [fourier_one]
  | succ k ih =>
    have h := fourier_product (𝓕 c)
    rw [LinearEquiv.symm_apply_apply] at h
    rw [pow_succ', pow_succ', ← ih]
    simp only [← Matrix.mul_assoc, h]

noncomputable def radiusSq (x : Samples d) (i : ZMod d) : ℂ :=
  ((x (i,0) ^ 2 + x (i,1) ^ 2 : ℝ) : ℂ)

theorem eval_integral (p : MvPolynomial (ZMod d) ℂ) (v : NNReal) :
    (∫ x, eval (radiusSq x) p ∂sampleMeasure d v) =
      ∑ m ∈ p.support, coeff m p * ∏ i, ((m i).factorial : ℂ) * ((v : ℝ) : ℂ) ^ m i := by
  have h (x : Samples d) : eval (radiusSq x) p =
      ∑ m ∈ p.support, coeff m p *
        ((∏ i, (x (i,0) ^ 2 + x (i,1) ^ 2) ^ m i : ℝ) : ℂ) := by
    conv_lhs => rw [p.as_sum, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp [radiusSq]
  simp_rw [h]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m _
    rw [integral_const_mul, integral_complex_ofReal, block_integral]
    push_cast
    rfl
  · intro m _
    exact ((block_integrable d v m).ofReal).const_mul _

theorem scaled_diag (T : Mat d) (x : Samples d) (k : ℕ) (i : ZMod d) :
    (scaled d T x ^ k) i i = ((T * Matrix.diagonal (radiusSq x)) ^ k) i i := by
  let a := fun l => star (z d x l)
  let B := T * Matrix.diagonal (z d x)
  have h₁ : scaled d T x = Matrix.diagonal a * B := by
    ext l m
    simp [scaled, B, a, mul_assoc]
  have h₂ : T * Matrix.diagonal (radiusSq x) = B * Matrix.diagonal a := by
    unfold B
    rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have he : radiusSq x = fun l => z d x l * a l := by
      funext l
      rw [mul_comm]
      change _ = (starRingEnd ℂ) (z d x l) * z d x l
      rw [← Complex.normSq_eq_conj_mul_self]
      simp [radiusSq, z, Complex.normSq_mk, sq]
    rw [he]
  rw [h₁, h₂]
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ, ← Matrix.mul_assoc, mul_pow_mul, Matrix.mul_assoc,
        pow_succ, ← Matrix.mul_assoc _ B (Matrix.diagonal a),
        Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem shift (c : ZMod d → ℂ) (k : ℕ) (v : NNReal) (i : ZMod d) :
    (∫ x, (scaled d (fun a b => c (a-b)) x ^ k) i i ∂sampleMeasure d v) =
    (∫ x, (scaled d (fun a b => c (a-b)) x ^ k) 0 0 ∂sampleMeasure d v) := by
  let e := Equiv.addRight i
  let f := Equiv.prodCongr e (Equiv.refl (Fin 2))
  let σ := MeasurableEquiv.piCongrLeft (fun _ => ℝ) f
  have hp : MeasurePreserving σ (sampleMeasure d v) (sampleMeasure d v) :=
    measurePreserving_piCongrLeft (fun _ => gaussianReal 0 (v/2)) f
  let T : Mat d := fun a b => c (a-b)
  rw [← hp.integral_comp' (fun x => (scaled d T x ^ k) i i)]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  have hz (l : ZMod d) : z d (σ x) (e l) = z d x l := by
    have he (p : ZMod d × Fin 2) : σ x (f p) = x p :=
      Equiv.piCongrLeft_apply_apply _ _ _ _
    exact congrArg₂ Complex.mk (he (l,0)) (he (l,1))
  let R := Matrix.reindexAlgEquiv ℂ ℂ e
  have hs : scaled d T (σ x) = R (scaled d T x) := by
    ext a b
    obtain ⟨l,rfl⟩ := e.surjective a
    obtain ⟨m,rfl⟩ := e.surjective b
    change star (z d (σ x) (e l)) * c (e l - e m) * z d (σ x) (e m) =
      scaled d T x (e.symm (e l)) (e.symm (e m))
    rw [hz, hz, e.symm_apply_apply, e.symm_apply_apply]
    simp [scaled, T, e]
  dsimp only
  rw [hs, ← map_pow R]
  change (scaled d T x ^ k) (e.symm i) (e.symm i) = _
  rw [show e.symm i = 0 by apply e.symm_apply_eq.mpr; simp [e]]

end P6M147419

open P6M147419 OMA.S_mo_147419_c2 MeasureTheory MvPolynomial ZMod

theorem OMA.solution : type_of% @OMA.S_mo_147419_c2.main := by
  intro d hd k c v i j
  split_ifs with hij
  · subst j
    rw [shift c k v i]
    unfold spectralMoment
    dsimp only
    rw [← P6M147419.eval_integral]
    apply integral_congr_ae
    refine ae_of_all _ (fun x => ?_)
    dsimp only
    refine (scaled_diag (Matrix.of (fun a b => c (a-b))) x k 0).trans ?_
    let φ : MvPolynomial (ZMod d) ℂ →+* ℂ := eval (radiusSq x)
    have hc (M : Mat d) : (M.map (C : ℂ →+* MvPolynomial (ZMod d) ℂ)).map φ = M := by
      ext a b
      simp [φ]
    have hX : (Matrix.diagonal (X : ZMod d → MvPolynomial (ZMod d) ℂ)).map φ =
        Matrix.diagonal (radiusSq x) := by
      rw [Matrix.diagonal_map (map_zero φ)]
      simp [φ]
    have hC : (Matrix.diagonal (fun r => (C ((𝓕 c) r) : MvPolynomial (ZMod d) ℂ))).map φ =
        Matrix.diagonal (𝓕 c) := by
      rw [Matrix.diagonal_map (map_zero φ)]
      simp [φ]
    have hmap (M : Matrix (ZMod d) (ZMod d) (MvPolynomial (ZMod d) ℂ)) :
        eval (radiusSq x) (M 0 0) = M.map φ 0 0 := rfl
    rw [hmap]
    simp only [Matrix.map_mul, Matrix.map_pow, hc, hX, hC, fourier_pow]
  · exact offdiag d k _ v i j hij
