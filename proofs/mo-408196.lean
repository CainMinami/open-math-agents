import OMAStatements.S_mo_408196

section

open MeasureTheory ProbabilityTheory OMA.S_mo_408196 Matrix

private lemma exp_rankOne {d : ℕ} (t : ℝ) (u : Fin d → ℝ) :
    NormedSpace.exp (t • vecMulVec u u) =
      1 + ((Real.exp (t * u ⬝ᵥ u) - 1) / (u ⬝ᵥ u)) • vecMulVec u u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hr : u ⬝ᵥ u ≠ 0 := mt dotProduct_self_eq_zero.1 hu
  have hpow (n : ℕ) : vecMulVec u u ^ (n + 1) = (u ⬝ᵥ u) ^ n • vecMulVec u u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, smul_mul_assoc, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul,
        ← pow_succ]
  have h : HasSum (fun n => ((n + 1).factorial : ℝ)⁻¹ • (t • vecMulVec u u) ^ (n + 1))
      (((Real.exp (t * u ⬝ᵥ u) - 1) / (u ⬝ᵥ u)) • vecMulVec u u) := by
    convert (((hasSum_nat_add_iff' 1).2 (NormedSpace.expSeries_div_hasSum_exp
      (t * u ⬝ᵥ u))).div_const (u ⬝ᵥ u)).smul_const (vecMulVec u u) using 1
    · ext1 n
      rw [smul_pow, hpow, smul_smul, smul_smul]
      congr 1
      field_simp
      ring
    · simp [Real.exp_eq_exp_ℝ]
  rw [NormedSpace.exp_eq_tsum ℝ]
  exact ((hasSum_nat_add_iff (f := fun n => (n.factorial : ℝ)⁻¹ • (t • vecMulVec u u) ^ n)
    1).1 h).tsum_eq.trans (by simp [add_comm])

private lemma integral_exp_sq {v : NNReal} {t : ℝ} (hv : (0 : ℝ) < v) (h : 0 < 1 - 2 * v * t) :
    ∫ x, Real.exp (t * x ^ 2) ∂gaussianReal 0 v = (√(1 - 2 * v * t))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by exact_mod_cast hv.ne')]
  have := hv.ne'
  have hf (x : ℝ) : gaussianPDFReal 0 v x • Real.exp (t * x ^ 2) =
      (√(2 * Real.pi * v))⁻¹ * Real.exp (-((1 - 2 * v * t) / (2 * v)) * x ^ 2) := by
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  simp_rw [hf]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_inv,
    ← Real.sqrt_mul (by positivity)]
  congr 1
  have := h.ne'
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_408196.main := by
  intro d hd σ hσ Ω _ P _ v hv hlaw t ht
  dsimp only
  have hD : 0 < 1 - 2 * σ ^ 2 * t := by
    have := (lt_div_iff₀ (by positivity)).1 ht
    linarith
  obtain ⟨w, hw, hlaw⟩ : ∃ w : NNReal, (w : ℝ) = σ ^ 2 ∧ ∀ i, HasLaw (v i) (gaussianReal 0 w) P :=
    ⟨_, rfl, hlaw⟩
  have hpi := iIndepFun.hasLaw_pi hlaw hv
  set μ := Measure.pi fun _ : Fin d => gaussianReal 0 w
  have hA : ∫ x, Real.exp (t * x ⬝ᵥ x) ∂μ = (1 - 2 * σ ^ 2 * t) ^ (-(d : ℝ) / 2) := by
    simp_rw [dotProduct, ← sq, Finset.mul_sum, Real.exp_sum]
    rw [integral_fintype_prod_eq_pow (fun y => Real.exp (t * y ^ 2)),
      integral_exp_sq (hw ▸ pow_pos hσ 2) (hw ▸ hD), Fintype.card_fin, hw,
      Real.sqrt_eq_rpow, ← Real.rpow_neg hD.le, ← Real.rpow_mul_natCast hD.le]
    congr 1
    ring
  have hA0 := Real.rpow_pos_of_pos hD (-(d : ℝ) / 2)
  generalize (1 - 2 * σ ^ 2 * t) ^ (-(d : ℝ) / 2) = A at hA hA0 ⊢
  have hint : Integrable (fun x => Real.exp (t * x ⬝ᵥ x)) μ :=
    .of_integral_ne_zero (hA.trans_ne hA0.ne')
  let g : (Fin d → ℝ) → ℝ := fun x => (Real.exp (t * x ⬝ᵥ x) - 1) / (x ⬝ᵥ x)
  have hg : Measurable g := by fun_prop
  have hgr (x : Fin d → ℝ) : g x * (x ⬝ᵥ x) = Real.exp (t * x ⬝ᵥ x) - 1 :=
    div_mul_cancel_of_imp fun h => by simp [h]
  have hgi (i j : Fin d) : Integrable (fun x => g x * (x i * x j)) μ := by
    refine (hint.sub (integrable_const 1)).mono (by fun_prop) (ae_of_all _ fun x => ?_)
    have hx (k : Fin d) : x k * x k ≤ x ⬝ᵥ x :=
      Finset.single_le_sum (fun k _ => mul_self_nonneg (x k)) (Finset.mem_univ k)
    rw [Pi.sub_apply, ← hgr, norm_mul, norm_mul (g x)]
    gcongr
    exact (abs_le.2 ⟨by nlinarith [hx i, hx j, sq_nonneg (x i + x j)],
      by nlinarith [hx i, hx j, sq_nonneg (x i - x j)]⟩).trans (le_abs_self _)
  have hsym (φ : (Fin d → ℝ) → Fin d → ℝ) (hφ : MeasurePreserving φ μ μ)
      (h : ∀ x, φ x ⬝ᵥ φ x = x ⬝ᵥ x) (i j : Fin d) :
      ∫ x, g x * (φ x i * φ x j) ∂μ = ∫ x, g x * (x i * x j) ∂μ := by
    have := integral_map (f := fun x => g x * (x i * x j)) hφ.aemeasurable (by fun_prop)
    rw [hφ.map_eq] at this
    simp only [this, g, h]
  have hI (i j : Fin d) : ∫ x, g x * (x i * x j) ∂μ = if i = j then (A - 1) / d else 0 := by
    split_ifs with hij
    · subst hij
      have hsw (k : Fin d) : ∫ x, g x * (x k * x k) ∂μ = ∫ x, g x * (x i * x i) ∂μ := by
        have := hsym (fun x => x ∘ Equiv.swap i k)
          ((measurePreserving_piCongrLeft _ (Equiv.swap i k)).symm _) (fun x => by simp) i i
        simpa using this
      have hsum : ∑ k, ∫ x, g x * (x k * x k) ∂μ = A - 1 := by
        rw [← integral_finsetSum _ fun k _ => hgi k k]
        simp_rw [← Finset.mul_sum]
        refine (integral_congr_ae (ae_of_all _ hgr)).trans ?_
        rw [integral_sub hint (integrable_const 1), hA]
        simp
      simp only [hsw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      rw [← hsum]
      field_simp
    · have := hsym (fun x k => (if k = i then -1 else 1) * x k)
        (measurePreserving_pi _ _ (f := fun k y => (if k = i then -1 else 1) * y) fun k =>
          ⟨by fun_prop, by rw [gaussianReal_map_const_mul]; split_ifs <;> simp⟩)
        (fun x => Finset.sum_congr rfl fun k _ => by dsimp; split_ifs <;> ring) i j
      simp [Ne.symm hij, integral_neg] at this
      linarith
  have hc : 0 < 1 + (A - 1) / d := by
    rw [sub_div, one_div]
    linarith [(Nat.cast_inv_le_one d : (d : ℝ)⁻¹ ≤ 1), div_pos hA0 (Nat.cast_pos.2 hd)]
  have hF (i j : Fin d) :
      Integrable (fun x => (1 : Matrix (Fin d) (Fin d) ℝ) i j + g x * (x i * x j)) μ :=
    (integrable_const _).add (hgi i j)
  have hW (ω : Ω) (i j : Fin d) : NormedSpace.exp (t • wishartMatrix v ω) i j =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j + g (v · ω) * (v i ω * v j ω) :=
    congr_fun₂ (exp_rankOne t (v · ω)) i j
  have hE : (of fun i j => ∫ ω, NormedSpace.exp (t • wishartMatrix v ω) i j ∂P) =
      (1 + (A - 1) / d) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    simp_rw [of_apply, hW]
    refine (hpi.integral_comp (hF i j).aestronglyMeasurable).trans ?_
    rw [integral_add (integrable_const _) (hgi i j), hI, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  refine ⟨fun i j => ?_, hc, hE, ?_⟩
  · simp_rw [hW]
    exact (hpi.map_eq ▸ hF i j).comp_aemeasurable hpi.aemeasurable
  · rw [hE, smul_one_eq_diagonal, smul_one_eq_diagonal, exp_diagonal, Pi.exp_def]
    simp [← Real.exp_eq_exp_ℝ, Real.exp_log hc]

end
