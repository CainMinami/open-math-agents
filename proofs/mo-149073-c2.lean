import OMAStatements.S_mo_149073_c2

/-!
# Proof of the full `SL(2, ℝ)` exponential-center characterization (`mo-149073-c2`)

The center of `SL(2, ℝ)` is `{1, -1}`. For any traceless `M`, `M^2 = (-det M) • 1`.
- When `det M = 0`, `M^2 = 0`, so `exp M = 1 + M`, which is central iff `M = 0`.
- When `det M < 0`, with `r = √(-det M)` the matrix `N = M + r • 1` satisfies `M N = r N`, hence
  `exp M * N = e^r • N`; taking traces rules out `exp M = ±1`.
- When `det M > 0`, with `θ = √(det M)` and `J = θ⁻¹ • M` (`J^2 = -1`), the algebra map
  `ℂ → M_2(ℝ)` sending `I` to `J` gives `exp M = cos θ • 1 + sin θ • J`.
-/

namespace OMA.P_mo_149073_c2

open Matrix NormedSpace OMA.S_mo_149073_c2

lemma inCenterSL2_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    InCenterSL2 A ↔ A = 1 ∨ A = -1 := by
  constructor
  · rintro ⟨hdet, hcomm⟩
    obtain ⟨r, hr, h⟩ := (Matrix.SpecialLinearGroup.mem_center_iff (A := ⟨A, hdet⟩)).1
      (Subgroup.mem_center_iff.2 fun g => Subtype.ext (hcomm g g.2).symm)
    change scalar (Fin 2) r = A at h
    rcases sq_eq_one_iff.1 (show r ^ 2 = 1 by simpa using hr) with rfl | rfl <;> simp [← h, -scalar_apply]
  · rintro (rfl | rfl) <;> exact ⟨by simp [det_fin_two], fun g _ => by simp⟩

lemma trace_zero_sq {M : Matrix (Fin 2) (Fin 2) ℝ} (htr : M.trace = 0) :
    M ^ 2 = (-M.det) • 1 := by
  have h := M.aeval_self_charpoly
  simp [charpoly_fin_two, htr, Algebra.algebraMap_eq_smul_one] at h
  rw [neg_smul, eq_neg_iff_add_eq_zero, h]

lemma zero_of_sq_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (htr : M.trace = 0) (hsq : M ^ 2 = 0)
    (hc : InCenterSL2 (exp M)) : M = 0 := by
  rw [inCenterSL2_iff, exp_eq_tsum ℝ] at hc
  dsimp only at hc
  rw [tsum_eq_sum (s := Finset.range 2) fun n hn => by
    rw [pow_eq_zero_of_le (by simp at hn; omega) hsq, smul_zero]] at hc
  simp [Finset.sum_range_succ] at hc
  refine hc.resolve_right fun h => ?_
  replace h := congrArg trace h
  norm_num [htr] at h

open scoped Matrix.Norms.Operator in
lemma not_of_sq_pos {M : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ} (hr : 0 < r) (htr : M.trace = 0)
    (hsq : M ^ 2 = r ^ 2 • 1) (h : exp M = 1 ∨ exp M = -1) : False := by
  have hN : SemiconjBy (M + r • 1) (algebraMap ℝ _ r) M := by
    simp [SemiconjBy, Algebra.algebraMap_eq_smul_one, mul_add, ← sq, hsq, smul_smul, add_comm]
  have h2 := congrArg trace hN.exp_right.eq
  rw [← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one] at h2
  have := mul_lt_mul_of_pos_right (Real.one_lt_exp_iff.2 hr) hr
  rcases h with h | h <;> erw [h] at h2 <;> simp [htr] at h2 <;> nlinarith

open scoped Matrix.Norms.Operator in
lemma exp_of_sq_neg {M : Matrix (Fin 2) (Fin 2) ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hsq : M ^ 2 = -(θ ^ 2) • 1) :
    exp M = Real.cos θ • 1 + Real.sin θ • θ⁻¹ • M := by
  let f := Complex.liftAux (θ⁻¹ • M) (by
    rw [smul_mul_smul_comm, ← sq M, hsq, smul_smul, ← neg_one_smul ℝ (1 : Matrix _ _ ℝ)]
    congr 1
    field_simp)
  have h := map_exp f f.toLinearMap.continuous_of_finiteDimensional (θ * Complex.I)
  rw [← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I] at h
  simp [f, hθ.ne', Algebra.algebraMap_eq_smul_one, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re] at h
  exact h.symm

lemma exp_param_eq (a b : ℝ) (k : ℕ) (hb : b ≠ 0) (hk : 1 ≤ k) :
    exp (!![a, b; -((k : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2) / b, -a] :
        Matrix (Fin 2) (Fin 2) ℝ) =
      (-1 : ℝ) ^ k • 1 := by
  have : 0 < k := hk
  rw [exp_of_sq_neg (θ := k * Real.pi) (by positivity), Real.cos_nat_mul_pi, Real.sin_nat_mul_pi,
    zero_smul, add_zero]
  rw [trace_zero_sq (by simp [trace_fin_two]), det_fin_two_of, mul_div_cancel₀ _ hb]
  ring_nf

lemma main_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (htr : M.trace = 0) :
    InCenterSL2 (exp M) ↔
      M = 0 ∨ ∃ (a b : ℝ) (k : ℕ), b ≠ 0 ∧ 1 ≤ k ∧
        M = !![a, b; -((k : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2) / b, -a] := by
  constructor
  · intro hc
    rcases lt_trichotomy M.det 0 with hneg | hzero | hpos
    · rw [← neg_pos] at hneg
      exact (not_of_sq_pos (Real.sqrt_pos.2 hneg) htr
        (by rw [trace_zero_sq htr, Real.sq_sqrt hneg.le]) ((inCenterSL2_iff _).1 hc)).elim
    · exact .inl (zero_of_sq_zero htr (by simp [trace_zero_sq htr, hzero]) hc)
    · right
      rw [inCenterSL2_iff, exp_of_sq_neg (Real.sqrt_pos.2 hpos)
        (by rw [trace_zero_sq htr, Real.sq_sqrt hpos.le])] at hc
      have hsin : Real.sin √M.det = 0 := by
        rw [Real.sin_eq_zero_iff_cos_eq]
        rcases hc with h | h <;> replace h := congrArg trace h <;> simp [htr] at h
        · left; linarith
        · right; linarith
      obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.1 hsin
      have h11 : M 1 1 = -M 0 0 := by
        rw [trace_fin_two] at htr; linarith
      have hk : (z.natAbs : ℝ) ^ 2 * Real.pi ^ 2 = M.det := by
        rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, ← mul_pow, hz, Real.sq_sqrt hpos.le]
      have hb : M 0 1 ≠ 0 := fun h0 => by
        rw [det_fin_two, h0, h11] at hpos; nlinarith [sq_nonneg (M 0 0)]
      refine ⟨M 0 0, M 0 1, z.natAbs, hb, Int.natAbs_pos.2 ?_, ?_⟩
      · rintro rfl
        simp at hz
        linarith [Real.sqrt_pos.2 hpos]
      rw [hk, det_fin_two, h11]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h11]
      field_simp
      ring
  · rintro (rfl | ⟨a, b, k, hb, hk, rfl⟩) <;> rw [inCenterSL2_iff]
    · exact .inl exp_zero
    · rw [exp_param_eq a b k hb hk]
      rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h]

end OMA.P_mo_149073_c2

theorem OMA.solution : type_of% @OMA.S_mo_149073_c2.main := by
  refine ⟨OMA.P_mo_149073_c2.main_iff, OMA.P_mo_149073_c2.exp_param_eq, fun a b hb hc => ?_,
    fun M htr ⟨n, hn⟩ hc => ?_, fun M U hc => ?_⟩
  · have h := OMA.P_mo_149073_c2.zero_of_sq_zero (M := !![a, b; -a ^ 2 / b, -a])
      (by simp [Matrix.trace_fin_two]) (by
        rw [OMA.P_mo_149073_c2.trace_zero_sq (by simp [Matrix.trace_fin_two]),
          Matrix.det_fin_two_of, mul_div_cancel₀ _ hb]
        ring_nf
        simp) hc
    exact hb (by simpa using congrFun (congrFun h 0) 1)
  · refine OMA.P_mo_149073_c2.zero_of_sq_zero htr ?_ hc
    have h : M.det = 0 := eq_zero_of_pow_eq_zero (n := n) (by rw [← Matrix.det_pow, hn, Matrix.det_zero])
    simp [OMA.P_mo_149073_c2.trace_zero_sq htr, h]
  · rw [OMA.P_mo_149073_c2.inCenterSL2_iff, Matrix.exp_units_conj] at *
    rcases hc with h | h <;> simp [h]
