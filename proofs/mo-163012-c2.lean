import OMAStatements.S_mo_163012_c2
open Matrix OMA.S_mo_163012_c2
open scoped ComplexConjugate Matrix.Norms.L2Operator

private lemma row {n : ℕ} (U : CMat n) (hu : U * Uᴴ = 1) (i : Fin n) :
    ∑ j, ‖U i j‖ ≤ Real.sqrt n := by
  have he := congrArg (fun X : CMat n => X i i) hu
  simp only [mul_apply, conjTranspose_apply, one_apply_eq, RCLike.star_def,
    Complex.mul_conj, ← Complex.sq_norm] at he
  have hs : ∑ j, ‖U i j‖ ^ 2 = 1 := by exact_mod_cast he
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ))
    (fun j => ‖U i j‖)
  apply Real.le_sqrt_of_sq_le
  simpa [hs] using hc

private lemma bound (n : ℕ) (hn : 2 ≤ n) (P : RMat n → Prop) : improved n P := by
  have : NeZero n := ⟨by omega⟩
  have hroot : 1 < Real.sqrt n := by
    apply Real.lt_sqrt_of_sq_lt; rw [one_pow]
    exact_mod_cast (show 1 < n by omega)
  refine ⟨(1 + Real.sqrt n) / 2, by positivity, by linarith, ?_⟩
  rintro a A ⟨ha, _, _⟩ _ δ hd
  let X : CMat n := A.map Complex.ofReal
  let z : ℂ := δ * Complex.I
  let M := pencil A δ
  have hx : X.IsHermitian := ha.map Complex.ofReal (by intro x; simp)
  have hm : IsUnit M := by
    have hz : z ∉ spectrum ℂ X := by
      intro h
      have e := congrArg Complex.im (hx.isSelfAdjoint.mem_spectrum_eq_re h)
      simp [z] at e
      exact hd.ne' e
    rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hz
    exact hz
  refine ⟨hm, ?_⟩
  intro i
  have hi : M⁻¹ * M = 1 := nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hm)
  have ht : Mᴴ = (-z) • (1 : CMat n) - X := by
    change (z • (1 : CMat n) - X)ᴴ = _
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hx.eq]
    simp [z]
  have hc : Mᴴ * M = M * Mᴴ := by
    rw [ht]
    change _ * (z • (1 : CMat n) - X) = (z • (1 : CMat n) - X) * _
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, neg_mul, mul_neg]
    abel
  let U := M⁻¹ * Mᴴ
  have hu : U * Uᴴ = 1 := by
    have hi' : Mᴴ * (M⁻¹)ᴴ = 1 := by
      rw [← conjTranspose_mul, hi, conjTranspose_one]
    unfold U
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc,
      mul_assoc M⁻¹, hc, ← mul_assoc, hi, one_mul, hi']
  have he : (1 : CMat n) - U = (2 * z) • M⁻¹ := by
    calc
      _ = M⁻¹ * (M - Mᴴ) := by rw [mul_sub, hi]
      _ = _ := by
        rw [ht]
        have hdiff : M - ((-z) • (1 : CMat n) - X) = (2*z) • (1 : CMat n) := by
          change z • (1 : CMat n) - X - _ = _
          rw [two_mul, add_smul, neg_smul]
          abel
        rw [hdiff, Matrix.mul_smul, mul_one]
  have hb : (2*δ) * (∑ j, ‖M⁻¹ i j‖) ≤ 1 + Real.sqrt n := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j, (‖(1 : CMat n) i j‖ + ‖U i j‖) := by
        apply Finset.sum_le_sum
        intro j _
        have e := congrArg (fun Y : CMat n => ‖Y i j‖) he
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, norm_mul] at e
        have hz : ‖z‖ = δ := by simp [z, abs_of_pos hd]
        rw [hz, Complex.norm_two] at e
        rw [← e]
        exact norm_sub_le _ _
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (by simp [Matrix.one_apply, apply_ite norm]) (row U hu i)
  apply (le_div_iff₀ hd).mpr
  change (∑ j, ‖M⁻¹ i j‖) * δ ≤ _
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_163012_c2.main := by
  intro n hn
  exact ⟨bound n hn _, bound n hn _⟩
