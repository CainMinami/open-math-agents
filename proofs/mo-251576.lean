import OMAStatements.S_mo_251576

namespace OMA.S_mo_251576
open Finset Matrix MeasureTheory ProbabilityTheory Filter Polynomial
open scoped BigOperators Topology
noncomputable section

private theorem frame_center {d : ℕ} (hd : 0<d) (a : Fin d) : ∑ i, frame d i a = 0 := by
  simp [Fintype.sum_option, frame, sum_sub_distrib, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hd.ne' : (d:ℝ)≠0)]

private theorem gram {d : ℕ} (hd : 0<d) (a b : Fin d) :
    ∑ i, frame d i a * frame d i b = if a=b then 1 else 0 := by
  have h : (d:ℝ)≠0 := Nat.cast_ne_zero.2 hd.ne'
  have hs : (Real.sqrt ((d:ℝ)+1))⁻¹^2*((d:ℝ)+1) = 1 := by
    rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  simp only [Fintype.sum_option, frame]
  generalize (Real.sqrt ((d:ℝ)+1))⁻¹ = s at hs ⊢
  simp [sub_mul, mul_sub, sum_sub_distrib, ite_mul, mul_ite, eq_comm (a := b)]
  split_ifs <;> field_simp <;> linear_combination hs

private theorem frame_orth {d : ℕ} (hd : 0<d) : (frame d)ᵀ * frame d = 1 := by
  ext a b
  simpa [Matrix.mul_apply, Matrix.one_apply] using gram hd a b

private theorem compress_sum {d m : ℕ} (p : Fin m → Perm d) :
    (frame d)ᵀ * ((∑ j, permMat (p j)) * frame d) = compressed p := by
  ext a b
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_apply, compressed]
  simp [Matrix.mul_apply, permMat, entry]

private theorem char_gen {d : ℕ} (hd : 0<d) {m : ℕ} (p : Fin m → Perm d) (t : ℝ) :
    ((∑ j, permMat (p j)) - t • meanMat d).charpoly = (X-C ((m:ℝ)-t)) * (compressed p).charpoly := by
  let c : Matrix (I d) Unit ℝ := of fun _ _ => (Real.sqrt ((d:ℝ)+1))⁻¹
  have hs : (Real.sqrt ((d:ℝ)+1))⁻¹ * (Real.sqrt ((d:ℝ)+1))⁻¹ = ((d:ℝ)+1)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hc : cᵀ * c = 1 := by
    ext
    simp [c, Matrix.mul_apply, hs, mul_inv_cancel₀ (show (d:ℝ)+1≠0 by positivity)]
  have hU : cᵀ * frame d = 0 := by
    ext
    simp [c, Matrix.mul_apply, ← mul_sum, frame_center hd]
  have hJ : meanMat d = c * cᵀ := by
    ext
    simp [c, Matrix.mul_apply, meanMat, hs]
  have hA : cᵀ * (∑ j, permMat (p j)) = (m:ℝ) • cᵀ := by
    ext
    rw [Matrix.mul_sum, Matrix.sum_apply]
    simp [c, Matrix.mul_apply, permMat, ← Equiv.eq_symm_apply]
  have hM : cᵀ * ((∑ j, permMat (p j)) - t • meanMat d) = ((m:ℝ)-t) • cᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_smul, hA, hJ, ← Matrix.mul_assoc, hc, Matrix.one_mul, sub_smul]
  have hR : ((∑ j, permMat (p j)) - t • meanMat d) * frame d = (∑ j, permMat (p j)) * frame d := by
    rw [Matrix.sub_mul, Matrix.smul_mul, hJ, Matrix.mul_assoc, hU, Matrix.mul_zero, smul_zero, sub_zero]
  let V := fromCols c (frame d)
  have hV : Vᵀ * V = 1 := by
    rw [transpose_fromCols, fromRows_mul_fromCols, hc, hU, frame_orth hd, ← transpose_transpose c,
      ← transpose_mul, hU, transpose_zero, fromBlocks_one]
  have hcard : Fintype.card (I d) = Fintype.card (Unit ⊕ Fin d) := by simp [I, Nat.add_comm]
  calc _ = (((∑ j, permMat (p j)) - t • meanMat d) * V * Vᵀ).charpoly := by
        rw [Matrix.mul_assoc, (mul_eq_one_comm_of_card_eq _ _ _ hcard).2 hV, Matrix.mul_one]
    _ = (Vᵀ * (((∑ j, permMat (p j)) - t • meanMat d) * V)).charpoly := by
        rw [charpoly_mul_comm_of_le _ _ hcard.ge, hcard, Nat.sub_self, pow_zero, one_mul]
    _ = _ := by
        rw [transpose_fromCols, mul_fromCols, fromRows_mul_fromCols, ← Matrix.mul_assoc cᵀ,
          ← Matrix.mul_assoc cᵀ, hM, Matrix.smul_mul, Matrix.smul_mul, hc, hU, smul_zero, hR,
          compress_sum, charpoly_fromBlocks_zero₁₂, smul_one_eq_diagonal, charpoly_diagonal]
        simp

private theorem literal_row {d m : ℕ} (p : Fin m → Perm d) (i : I d) :
    ∑ j, ((∑ t, permMat (p t))-meanMat d) i j = (m:ℝ)-1 := by
  simp only [Matrix.sub_apply, Matrix.sum_apply, sum_sub_distrib]
  rw [sum_comm]
  simp [permMat, meanMat, mul_inv_cancel₀ (show (d:ℝ)+1≠0 by positivity)]

private theorem avg_pre {d : ℕ} (τ : Perm d) (f : Perm d → ℝ) : 𝔼 π, f (π * τ) = 𝔼 π, f π :=
  Fintype.expect_equiv (Equiv.mulRight τ) _ _ fun _ => rfl

private theorem avg_single {d : ℕ} (v : I d → ℝ) (i : I d) :
    𝔼 π : Perm d, v (π i) = (∑ j, v j)/((d:ℝ)+1) := by
  have same (j : I d) : 𝔼 π : Perm d, v (π j) = 𝔼 π : Perm d, v (π i) := by
    simpa using avg_pre (Equiv.swap i j) fun π => v (π i)
  have hh : ∑ j : I d, 𝔼 π : Perm d, v (π j) = ∑ j, v j := by
    simp only [← expect_sum_comm, Equiv.sum_comp, Fintype.expect_const]
  rw [← hh]
  simp [same, Nat.cast_add_one_ne_zero]

private theorem pair_mean {d : ℕ} (hd : 0<d) (v q : I d → ℝ) (hq : ∑ j, q j=0) (i j : I d) :
    𝔼 π : Perm d, v (π i)*q (π j) =
      (if i=j then (∑ l, v l*q l)/d else 0) - (∑ l, v l*q l)/((d:ℝ)+1)/d := by
  have hn : (d:ℝ)≠0 := Nat.cast_ne_zero.2 hd.ne'
  split_ifs with hij
  · subst j
    rw [avg_single fun l => v l*q l]
    field_simp
    ring
  let f (l : I d) := 𝔼 π : Perm d, v (π i)*q (π l)
  have same (l : I d) (hl : l≠i) : f l=f j := by
    simpa [f, Equiv.swap_apply_of_ne_of_ne hij hl.symm] using
      avg_pre (Equiv.swap j l) fun π => v (π i)*q (π j)
  have hsum : ∑ l, f l=0 := by
    simp only [f, ← expect_sum_comm, ← mul_sum, Equiv.sum_comp, hq, mul_zero, Fintype.expect_const]
  rw [← sum_erase_add _ _ (mem_univ i), sum_congr rfl fun l hl => same l (ne_of_mem_erase hl)] at hsum
  simp [f, avg_single fun l => v l*q l, -Fintype.sum_option] at hsum
  rw [zero_sub, ← neg_div, eq_div_iff hn]
  linarith

private def y {d : ℕ} (π : Perm d) (a : Fin d × Fin d) : ℝ := Real.sqrt d * entry π a.1 a.2
private def z {d : ℕ} (t : E d) (π : Perm d) : ℝ := ∑ a, t a * y π a

private theorem ymean {d : ℕ} (hd : 0<d) (a : Fin d × Fin d) : 𝔼 π : Perm d, y π a = 0 := by
  simp only [y, entry, ← mul_expect, expect_sum_comm]
  simp only [avg_single fun i => frame d i a.2, frame_center hd, zero_div, mul_zero, sum_const_zero]

private theorem ypair {d : ℕ} (hd : 0<d) (a b : Fin d × Fin d) :
    𝔼 π : Perm d, y π a * y π b=if a=b then 1 else 0 := by
  have expand (π : Perm d) : y π a*y π b =
      d * ∑ i, ∑ j, (frame d i a.1*frame d j b.1)*(frame d (π i) a.2*frame d (π j) b.2) := by
    rw [y, y, mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), entry, entry, sum_mul_sum]
    simp only [mul_mul_mul_comm]
  simp only [expand, ← mul_expect, expect_sum_comm, pair_mean hd (frame d · a.2) _ (frame_center hd _), gram hd,
    mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, ← sum_mul,
    ← mul_sum, frame_center hd, zero_mul, sub_zero]
  have hn : (d:ℝ)≠0 := Nat.cast_ne_zero.2 hd.ne'
  by_cases h₁ : a.1=b.1 <;> by_cases h₂ : a.2=b.2 <;> simp [Prod.ext_iff,h₁,h₂,hn]

private theorem zmom {d : ℕ} (hd : 0<d) (t : E d) :
    𝔼 π, z t π=0 ∧ 𝔼 π, (z t π)^2=‖t‖^2 := by
  constructor
  · simp only [z, expect_sum_comm, ← mul_expect, ymean hd, mul_zero, sum_const_zero]
  · have expand (π : Perm d) : (z t π)^2 = ∑ a, ∑ b, (t a*t b)*(y π a*y π b) := by
      simp only [z, sq, sum_mul_sum, mul_mul_mul_comm]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [expand, expect_sum_comm, ← mul_expect, ypair hd, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true, sq]

private theorem proj_obs {d m : ℕ} (p : Fin m → Perm d) (t : E d) :
    inner ℝ (observed p) t = (Real.sqrt m)⁻¹ * ∑ j, z t (p j) := by
  change (∑ a, t a * ((Real.sqrt m)⁻¹*(Real.sqrt d * ∑ j, entry (p j) a.1 a.2)))=_
  simp only [z, y, mul_sum]
  rw [sum_comm]
  congr! 2
  ring

private theorem uniform_integral {α K : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [RCLike K] (f : α → K) :
    ∫ x, f x ∂(PMF.uniformOfFintype α).toMeasure = 𝔼 x, f x := by
  rw [PMF.integral_eq_sum, Fintype.expect_eq_sum_div_card]
  simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, RCLike.real_smul_eq_coe_mul,
    ← mul_sum, div_eq_inv_mul]

private theorem normal_limit {d : ℕ} (hd : 0<d) :
    Tendsto (law d) atTop (𝓝 (⟨stdGaussian (E d), inferInstance⟩ : ProbabilityMeasure (E d))) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  change Tendsto _ _ (𝓝 (charFun (stdGaussian (E d)) t))
  rw [charFun_stdGaussian]
  by_cases ht : t=0
  · simp [ht]
  have hnorm : ‖t‖≠0 := norm_ne_zero_iff.mpr ht
  let : MeasurableSpace (Perm d) := ⊤
  have h₀ : ∫ π, z t π / ‖t‖ ∂(PMF.uniformOfFintype (Perm d)).toMeasure = 0 := by
    rw [uniform_integral, ← expect_div, (zmom hd t).1, zero_div]
  have h₁ : ∫ π, (z t π / ‖t‖)^2 ∂(PMF.uniformOfFintype (Perm d)).toMeasure = 1 := by
    simp only [uniform_integral, div_pow, ← expect_div, (zmom hd t).2, div_self (pow_ne_zero 2 hnorm)]
  refine (tendsto_charFun_inv_sqrt_mul_pow (X := fun π => z t π / ‖t‖)
    Measurable.of_discrete.aemeasurable h₀ h₁ ‖t‖).congr fun m => ?_
  rw [charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable (by fun_prop), uniform_integral, expect_pow]
  change _=charFun ((PMF.uniformOfFintype (Fin m → Perm d)).map observed).toMeasure t
  rw [charFun_apply, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop), uniform_integral, Fintype.piFinset_univ]
  refine expect_congr rfl fun p _ => ?_
  rw [proj_obs]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum, sum_mul, Complex.exp_sum]
  refine prod_congr rfl fun j _ => ?_
  push_cast
  have hc : (‖t‖:ℂ)≠0 := by exact_mod_cast hnorm
  field_simp

private theorem coeff_cont (d : ℕ) : Continuous (coefficients d) :=
  continuous_pi fun k => (((charpoly.univ ℝ (Fin d)).coeff (d-k.val)).continuous_eval.comp
    (PiLp.continuous_ofLp 2 _)).congr fun x => charpoly.univ_coeff_eval₂Hom _ (RingHom.id ℝ) x.ofLp _
end
end OMA.S_mo_251576

open OMA.S_mo_251576 in
theorem OMA.solution : type_of% @OMA.S_mo_251576.main := by
  intro d hd
  refine ⟨frame_orth hd, fun m p => ⟨by simpa using char_gen hd p m, by simpa using char_gen hd p 1, literal_row p⟩,
    normal_limit hd, coeff_cont d, ?_⟩
  exact MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (normal_limit hd) (coeff_cont d)
