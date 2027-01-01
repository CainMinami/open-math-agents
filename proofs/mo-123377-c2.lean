import OMAStatements.S_mo_123377_c2

open Matrix Polynomial OMA.S_mo_123377_c2

private theorem reflectPhase {m : ℕ} (hm : 1 < m) (K : ℝ) (j : Fin m) :
    phase m K j.rev = -phase m K j := by
  have hd : (m : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < m := by exact_mod_cast hm
    linarith
  unfold phase
  rw [Fin.val_rev, Nat.cast_sub (by omega : j.val + 1 ≤ m), Nat.cast_add, Nat.cast_one]
  have h : -K + ((m : ℝ) - (j.val + 1)) * (2*K / (m-1)) =
      -(-K + j.val * (2*K / (m-1))) := by
    field_simp
    ring
  rw [h, Real.sin_neg, mul_neg]

private theorem gramEntry {n m : ℕ} (hm : 1 < m) (K : ℝ) (a b : Fin n) :
    (samples n m K * (samples n m K)ᴴ) a b =
      (moment m K ((a.val : ℝ) - b.val) : ℂ) := by
  let d : ℝ := a.val - (b.val : ℝ)
  rw [Matrix.mul_apply]
  trans ∑ j : Fin m, Complex.exp (((d * phase m K j : ℝ) : ℂ) * Complex.I)
  · apply Finset.sum_congr rfl
    intro j _
    simp only [conjTranspose_apply, samples, of_apply, Complex.star_def,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    unfold d
    push_cast
    ring_nf
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, moment, d]
  · simp only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im]
    let f := fun j : Fin m => Real.sin (d * phase m K j)
    have h : (∑ j, f j) = -(∑ j, f j) := by
      rw [← Finset.sum_neg_distrib]
      refine (Equiv.sum_comp Fin.revPerm f).symm.trans ?_
      apply Finset.sum_congr rfl
      intro j _
      change Real.sin (d * phase m K j.rev) = -Real.sin (d * phase m K j)
      rw [reflectPhase hm, mul_neg, Real.sin_neg]
    change (∑ j, f j) = 0
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_123377_c2.main := by
  intro n m K T hn hnm _ _ _
  dsimp only
  have hm : 1 < m := by omega
  have hp : (samples n m K * (samples n m K)ᴴ).charpoly = spectralPoly n m K := by
    rw [Matrix.charpoly, Matrix.det_apply, spectralPoly]
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : σ i = i
    · rw [if_pos h, h, charmatrix_apply_eq, gramEntry hm]
      simp [moment]
    · rw [if_neg h, charmatrix_apply_ne _ _ _ h, gramEntry hm]
  refine ⟨hp, fun z => ?_⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hp]
