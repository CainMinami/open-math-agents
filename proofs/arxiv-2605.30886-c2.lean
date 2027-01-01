import OMAStatements.S_arxiv_2605_30886_c2

/-!
# Proof of `arxiv-2605.30886-c2`

Self-contained proof of Theorem 3 (`thm:dg-lq-solution`), GRDE
(`eq:generalized_riccati`), Appendix C (`app:thm:dg-lq-solution`), and
the parent covariance-allocation lemma (`arxiv-2605.30886`).
Credit: @yhay81
-/

open Matrix MeasureTheory Set Filter

namespace OMA.P_arxiv_2605_30886_c2

private lemma isHerm_iff_tr {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A.IsHermitian ↔ Aᵀ = A := by
  simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]

private lemma herm_tr {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Aᵀ = A :=
  isHerm_iff_tr.mp hA

private lemma dot_mulVec_sym {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (x y : Fin n → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, herm_tr hA, dotProduct_comm]

private lemma tr_vecMulVec_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (A * vecMulVec v v).trace = v ⬝ᵥ (A *ᵥ v) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, mulVec, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

private lemma trace_transpose_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Aᵀ.trace = A.trace :=
  Matrix.trace_transpose A

private lemma psd_vecMulVec {n : ℕ} (v : Fin n → ℝ) :
    (vecMulVec v v).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star v

private lemma psd_spectral_form {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ (∀ i, 0 ≤ lam i) ∧ B = U * diagonal lam * Uᵀ := by
  let U : Matrix (Fin n) (Fin n) ℝ := hB.1.eigenvectorUnitary
  let lam : Fin n → ℝ := hB.1.eigenvalues
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) ℝ := hB.1.eigenvectorUnitary.property
  have hU1 : Uᵀ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff'.mp hU_mem)
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hU2 : U * Uᵀ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff.mp hU_mem)
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hspec : B = U * diagonal lam * Uᵀ := by
    have h := hB.1.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  exact ⟨U, lam, hU1, hU2, fun i => hB.eigenvalues_nonneg i, hspec⟩

private lemma posDef_spectral_form {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ (∀ i, 0 < lam i) ∧ R = U * diagonal lam * Uᵀ := by
  let U : Matrix (Fin n) (Fin n) ℝ := hR.1.eigenvectorUnitary
  let lam : Fin n → ℝ := hR.1.eigenvalues
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) ℝ := hR.1.eigenvectorUnitary.property
  have hU1 : Uᵀ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff'.mp hU_mem)
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hU2 : U * Uᵀ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff.mp hU_mem)
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hspec : R = U * diagonal lam * Uᵀ := by
    have h := hR.1.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  exact ⟨U, lam, hU1, hU2, fun i => hR.eigenvalues_pos i, hspec⟩

private lemma psd_trace_mul_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  rcases psd_spectral_form hB with ⟨U, lam, _, _, hlam, hspec⟩
  rw [hspec]
  have hcyc : (A * (U * diagonal lam * Uᵀ)).trace = ((Uᵀ * A * U) * diagonal lam).trace := by
    rw [show A * (U * diagonal lam * Uᵀ) = (A * U * diagonal lam) * Uᵀ by simp [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [hcyc]
  have hUAU : (Uᵀ * A * U).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same U
  have hdiag : ((Uᵀ * A * U) * diagonal lam).trace = ∑ i : Fin n, (Uᵀ * A * U) i i * lam i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hdiag]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hUAU.diag_nonneg) (hlam i)

private lemma psd_mul_eq_zero_of_trace_eq_zero {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : (A * B).trace = 0) : A * B = 0 := by
  rcases psd_spectral_form hB with ⟨U, lam, _, _, hlam, hspec⟩
  rw [hspec] at htr ⊢
  have hcyc : (A * (U * diagonal lam * Uᵀ)).trace = ((Uᵀ * A * U) * diagonal lam).trace := by
    rw [show A * (U * diagonal lam * Uᵀ) = (A * U * diagonal lam) * Uᵀ by simp [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [hcyc] at htr
  have hUAU : (Uᵀ * A * U).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same U
  have hdiag : ((Uᵀ * A * U) * diagonal lam).trace = ∑ i : Fin n, (Uᵀ * A * U) i i * lam i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hdiag] at htr
  have hzero_term : ∀ i : Fin n, (Uᵀ * A * U) i i * lam i = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg hUAU.diag_nonneg (hlam j))).mp
      htr i (Finset.mem_univ i)
  have hAUD : A * U * diagonal lam = 0 := by
    ext r i
    have hmul : (A * U * diagonal lam) r i = (A *ᵥ (fun k => U k i)) r * lam i := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply, mulVec, dotProduct]
    rw [hmul, Matrix.zero_apply]
    rcases mul_eq_zero.mp (hzero_term i) with hdiag0 | hlam0
    · have hquad : (fun k => U k i) ⬝ᵥ (A *ᵥ (fun k => U k i)) = 0 := by
        have heq : (Uᵀ * A * U) i i = (fun k => U k i) ⬝ᵥ (A *ᵥ (fun k => U k i)) := by
          simp [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec,
            Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
        rw [← heq, hdiag0]
      have hAv : A *ᵥ (fun k => U k i) = 0 := by
        exact (hA.dotProduct_mulVec_zero_iff _).mp (by simpa using hquad)
      rw [hAv, Pi.zero_apply, zero_mul]
    · rw [hlam0, mul_zero]
  rw [show A * (U * diagonal lam * Uᵀ) = (A * U * diagonal lam) * Uᵀ by simp [Matrix.mul_assoc],
    hAUD, Matrix.zero_mul]

private lemma posDef_add_psd {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.1.add hB.1, fun x hx => ?_⟩
  have h1 : 0 < x ⬝ᵥ (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ x ⬝ᵥ (B *ᵥ x) := by simpa using hB.dotProduct_mulVec_nonneg x
  simp [Matrix.add_mulVec, dotProduct_add]
  linarith

private lemma posDef_smul_one_add {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) {lam : ℝ} (hlam : 0 ≤ lam) :
    (R + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  apply posDef_add_psd hR
  exact Matrix.PosSemidef.one.smul hlam

private lemma posDef_mul_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

private lemma posDef_inv_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

private lemma posDef_inv_isHerm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A⁻¹.IsHermitian := by
  rw [isHerm_iff_tr]
  have h := Matrix.transpose_nonsing_inv A
  rw [herm_tr hA.1] at h
  exact h

private lemma posDef_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A⁻¹.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨posDef_inv_isHerm hA, fun x hx => ?_⟩
  have hne : A⁻¹ *ᵥ x ≠ 0 := by
    intro h0
    have := congrArg (A *ᵥ ·) h0
    simp [mulVec_mulVec, posDef_mul_inv hA] at this
    exact hx this
  have hpos : 0 < (A⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ x)) := by
    simpa using hA.dotProduct_mulVec_pos hne
  simpa [mulVec_mulVec, posDef_mul_inv hA, dotProduct_comm] using hpos

private lemma posDef_eq_zero_of_trace_eq_zero {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) (htr : (A * B).trace = 0) : B = 0 := by
  have h0 := psd_mul_eq_zero_of_trace_eq_zero hA.posSemidef hB htr
  calc B = (A⁻¹ * A) * B := by rw [posDef_inv_mul hA, Matrix.one_mul]
    _ = A⁻¹ * (A * B) := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.mul_zero]

private lemma inv_add_smul_spectral {n : ℕ} {R U : Matrix (Fin n) (Fin n) ℝ} {rho : Fin n → ℝ}
    (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1) (hR : R = U * Matrix.diagonal rho * Uᵀ)
    {lam : ℝ} (hne : ∀ i, rho i + lam ≠ 0) :
    (R + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      U * Matrix.diagonal (fun i => (rho i + lam)⁻¹) * Uᵀ := by
  have hsum : R + lam • (1 : Matrix (Fin n) (Fin n) ℝ) =
      U * Matrix.diagonal (fun i => rho i + lam) * Uᵀ := by
    rw [hR, show lam • (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => lam) * Uᵀ by
      have hd : Matrix.diagonal (fun _ : Fin n => lam) = lam • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2]]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring
  apply Matrix.inv_eq_right_inv
  rw [hsum]
  calc U * Matrix.diagonal (fun i => rho i + lam) * Uᵀ *
        (U * Matrix.diagonal (fun i => (rho i + lam)⁻¹) * Uᵀ)
      = U * Matrix.diagonal (fun i => rho i + lam) * (Uᵀ * U) *
        Matrix.diagonal (fun i => (rho i + lam)⁻¹) * Uᵀ := by simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => rho i + lam) *
        Matrix.diagonal (fun i => (rho i + lam)⁻¹)) * Uᵀ := by
        rw [hU1, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = U * 1 * Uᵀ := by
        congr 2
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (hne i)]
    _ = 1 := by rw [Matrix.mul_one, hU2]

private lemma psd_block_quad {d m : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} {M : Matrix (Fin d) (Fin m) ℝ}
    {W : Matrix (Fin m) (Fin m) ℝ} (K : Matrix (Fin m) (Fin d) ℝ)
    (hZ : (fromBlocks S M Mᵀ W).PosSemidef) :
    (K * S * Kᵀ - K * M - Mᵀ * Kᵀ + W).PosSemidef := by
  let G : Matrix (Fin d ⊕ Fin m) (Fin m) ℝ :=
    Matrix.of (Sum.elim (fun i j => K j i) (fun i j => if i = j then (-1 : ℝ) else 0))
  have hG : (Gᴴ * fromBlocks S M Mᵀ W * G).PosSemidef := hZ.conjTranspose_mul_mul_same G
  have heq : Gᴴ * fromBlocks S M Mᵀ W * G = K * S * Kᵀ - K * M - Mᵀ * Kᵀ + W := by
    ext i j
    simp only [G, conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
    simp only [ite_mul, neg_mul, one_mul, zero_mul, mul_ite, mul_neg, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_mul,
      sub_eq_add_neg, add_assoc]
    ring
  rwa [heq] at hG

private lemma opt_block_psd {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (K : Matrix (Fin m) (Fin d) ℝ) :
    (fromBlocks S (S * Kᵀ) (S * Kᵀ)ᵀ (K * S * Kᵀ)).PosSemidef := by
  let H : Matrix (Fin d) (Fin d ⊕ Fin m) ℝ :=
    Matrix.of (fun r => Sum.elim (fun c => if r = c then (1 : ℝ) else 0) (fun c => K c r))
  have hH : (Hᴴ * S * H).PosSemidef := hS.conjTranspose_mul_mul_same H
  have heq : Hᴴ * S * H = fromBlocks S (S * Kᵀ) (S * Kᵀ)ᵀ (K * S * Kᵀ) := by
    ext i j
    cases i <;> cases j <;>
      simp [H, conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, herm_tr hS.1, Finset.sum_mul, mul_assoc]
  rwa [heq] at hH

private lemma trace_eq_sum_diag_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) : 0 ≤ M.trace := hM.trace_nonneg

-- Parent lemma (conjunct 1)
private lemma parent_lemma :
    ∀ (n : ℕ) (Qm : Matrix (Fin n) (Fin n) ℝ)
      (v : Fin n → ℝ) (eig c : ℝ), Qm.IsHermitian →
      v ⬝ᵥ v = 1 → Qm *ᵥ v = eig • v →
      (eig • (1 : Matrix (Fin n) (Fin n) ℝ) - Qm).PosSemidef →
      0 ≤ c →
      let candidate : Matrix (Fin n) (Fin n) ℝ := if 0 < eig then c • vecMulVec v v else 0
      candidate.PosSemidef ∧ candidate.trace ≤ c ∧
        (∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → S.trace ≤ c →
          (Qm * S).trace ≤ (Qm * candidate).trace) ∧
        (0 < eig → candidate.trace = c) := by
  intro n Qm v eig c _ hv hQv hup hc
  dsimp only
  split_ifs with heig
  · refine ⟨(psd_vecMulVec v).smul hc, ?_, ?_, ?_⟩
    · simp [Matrix.trace_smul, Matrix.trace_vecMulVec, hv, smul_eq_mul]
    · intro S hS hStr
      have h1 : 0 ≤ ((eig • (1 : Matrix (Fin n) (Fin n) ℝ) - Qm) * S).trace :=
        psd_trace_mul_nonneg hup hS
      have h2 : (Qm * S).trace ≤ eig * S.trace := by
        have : ((eig • (1 : Matrix (Fin n) (Fin n) ℝ) - Qm) * S).trace =
            eig * S.trace - (Qm * S).trace := by
          simp [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul]
        linarith
      have h3 : (Qm * (c • vecMulVec v v)).trace = eig * c := by
        rw [Matrix.mul_smul, Matrix.trace_smul, tr_vecMulVec_mul, hQv,
          dotProduct_smul, hv, smul_eq_mul, smul_eq_mul]; ring
      rw [h3]
      nlinarith
    · intro _
      simp [Matrix.trace_smul, Matrix.trace_vecMulVec, hv, smul_eq_mul]
  · have hle : eig ≤ 0 := le_of_not_gt heig
    refine ⟨Matrix.PosSemidef.zero, by simpa using hc, ?_, fun h => absurd h heig⟩
    intro S hS _
    have h1 : 0 ≤ ((eig • (1 : Matrix (Fin n) (Fin n) ℝ) - Qm) * S).trace :=
      psd_trace_mul_nonneg hup hS
    have h2 : (Qm * S).trace ≤ eig * S.trace := by
      have : ((eig • (1 : Matrix (Fin n) (Fin n) ℝ) - Qm) * S).trace =
          eig * S.trace - (Qm * S).trace := by
        simp [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul]
      linarith
    have h3 : eig * S.trace ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hS.trace_nonneg
    simpa using le_trans h2 h3

-- Finite-set splitting helpers for piecewise C¹ functions
private lemma le_of_hasDerivAt_nonpos_diff_finset {a b : ℝ} {f f' : ℝ → ℝ} {F : Finset ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, s ∉ F → HasDerivAt f (f' s) s ∧ f' s ≤ 0) :
    f b ≤ f a := by
  suffices h : ∀ k : ℕ, ∀ a b : ℝ, a ≤ b → (F.filter (fun r => a < r ∧ r < b)).card = k →
      ContinuousOn f (Icc a b) →
      (∀ s ∈ Ioo a b, s ∉ F → HasDerivAt f (f' s) s ∧ f' s ≤ 0) →
      f b ≤ f a from h _ a b hab rfl hcont hderiv
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b hab hcard hc hd
    by_cases hne : (F.filter (fun r => a < r ∧ r < b)).Nonempty
    · obtain ⟨m, hm⟩ := hne
      have hmF : m ∈ F := (Finset.mem_filter.mp hm).1
      have hma : a < m := (Finset.mem_filter.mp hm).2.1
      have hmb : m < b := (Finset.mem_filter.mp hm).2.2
      have hsub1 : F.filter (fun r => a < r ∧ r < m) ⊂ F.filter (fun r => a < r ∧ r < b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun r hr => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter] at hr ⊢
          exact ⟨hr.1, hr.2.1, lt_trans hr.2.2 hmb⟩
        · have : m ∈ F.filter (fun r => a < r ∧ r < m) := heq ▸ hm
          exact lt_irrefl m (Finset.mem_filter.mp this).2.2
      have hsub2 : F.filter (fun r => m < r ∧ r < b) ⊂ F.filter (fun r => a < r ∧ r < b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun r hr => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter] at hr ⊢
          exact ⟨hr.1, lt_trans hma hr.2.1, hr.2.2⟩
        · have : m ∈ F.filter (fun r => m < r ∧ r < b) := heq ▸ hm
          exact lt_irrefl m (Finset.mem_filter.mp this).2.1
      have h1 : f m ≤ f a := ih _ (hcard ▸ Finset.card_lt_card hsub1) a m hma.le rfl
        (hc.mono (Icc_subset_Icc_right hmb.le))
        (fun s hs hsF => hd s ⟨hs.1, lt_trans hs.2 hmb⟩ hsF)
      have h2 : f b ≤ f m := ih _ (hcard ▸ Finset.card_lt_card hsub2) m b hmb.le rfl
        (hc.mono (Icc_subset_Icc_left hma.le))
        (fun s hs hsF => hd s ⟨lt_trans hma hs.1, hs.2⟩ hsF)
      exact le_trans h2 h1
    · have hempty : ∀ s ∈ Ioo a b, s ∉ F := by
        intro s hs hsF
        exact hne ⟨s, Finset.mem_filter.mpr ⟨hsF, hs.1, hs.2⟩⟩
      have hanti : AntitoneOn f (Icc a b) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
        · rw [interior_Icc]
          intro s hs
          exact (hd s hs (hempty s hs)).1.differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro s hs
          rw [(hd s hs (hempty s hs)).1.deriv]
          exact (hd s hs (hempty s hs)).2
      exact hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private lemma integral_eq_sub_diff_finset {a b : ℝ} {f f' : ℝ → ℝ} {F : Finset ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, s ∉ F → HasDerivAt f (f' s) s)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ s in a..b, f' s = f b - f a := by
  suffices h : ∀ k : ℕ, ∀ a b : ℝ, a ≤ b → (F.filter (fun r => a < r ∧ r < b)).card = k →
      ContinuousOn f (Icc a b) →
      (∀ s ∈ Ioo a b, s ∉ F → HasDerivAt f (f' s) s) →
      IntervalIntegrable f' volume a b →
      ∫ s in a..b, f' s = f b - f a from h _ a b hab rfl hcont hderiv hint
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b hab hcard hc hd hi
    by_cases hne : (F.filter (fun r => a < r ∧ r < b)).Nonempty
    · obtain ⟨m, hm⟩ := hne
      have hma : a < m := (Finset.mem_filter.mp hm).2.1
      have hmb : m < b := (Finset.mem_filter.mp hm).2.2
      have hsub1 : F.filter (fun r => a < r ∧ r < m) ⊂ F.filter (fun r => a < r ∧ r < b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun r hr => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter] at hr ⊢
          exact ⟨hr.1, hr.2.1, lt_trans hr.2.2 hmb⟩
        · have : m ∈ F.filter (fun r => a < r ∧ r < m) := heq ▸ hm
          exact lt_irrefl m (Finset.mem_filter.mp this).2.2
      have hsub2 : F.filter (fun r => m < r ∧ r < b) ⊂ F.filter (fun r => a < r ∧ r < b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun r hr => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter] at hr ⊢
          exact ⟨hr.1, lt_trans hma hr.2.1, hr.2.2⟩
        · have : m ∈ F.filter (fun r => m < r ∧ r < b) := heq ▸ hm
          exact lt_irrefl m (Finset.mem_filter.mp this).2.1
      have hi1 : IntervalIntegrable f' volume a m :=
        hi.mono_set (uIcc_subset_uIcc (left_mem_uIcc)
          (by rw [uIcc_of_le hab]; exact ⟨hma.le, hmb.le⟩))
      have hi2 : IntervalIntegrable f' volume m b :=
        hi.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le hab]; exact ⟨hma.le, hmb.le⟩) (right_mem_uIcc))
      have h1 := ih _ (hcard ▸ Finset.card_lt_card hsub1) a m hma.le rfl
        (hc.mono (Icc_subset_Icc_right hmb.le))
        (fun s hs hsF => hd s ⟨hs.1, lt_trans hs.2 hmb⟩ hsF) hi1
      have h2 := ih _ (hcard ▸ Finset.card_lt_card hsub2) m b hmb.le rfl
        (hc.mono (Icc_subset_Icc_left hma.le))
        (fun s hs hsF => hd s ⟨lt_trans hma hs.1, hs.2⟩ hsF) hi2
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2]
      ring
    · have hempty : ∀ s ∈ Ioo a b, s ∉ F := by
        intro s hs hsF
        exact hne ⟨s, Finset.mem_filter.mpr ⟨hsF, hs.1, hs.2⟩⟩
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
        (fun s hs => hd s hs (hempty s hs)) hi

private lemma integral_nonneg_diff_finset {a b : ℝ} {g : ℝ → ℝ} {F : Finset ℝ}
    (hab : a ≤ b) (hg : ∀ s ∈ Ioo a b, s ∉ F → 0 ≤ g s) :
    0 ≤ ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab]
  apply MeasureTheory.integral_nonneg_of_ae
  have hF0 : volume ((F : Set ℝ)) = 0 := (F.finite_toSet.measure_zero volume)
  have hIoc : volume ({b} : Set ℝ) = 0 := by simp
  have hae : ∀ᵐ s ∂(volume.restrict (Ioc a b)), s ∈ Ioo a b ∧ s ∉ F := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hnotF : ∀ᵐ s ∂volume, s ∉ (F : Set ℝ) := by
      rw [ae_iff]; simpa using hF0
    have hnotb : ∀ᵐ s ∂volume, s ≠ b := by
      rw [ae_iff]; simpa using hIoc
    filter_upwards [hnotF, hnotb] with s hsF hsb hs
    exact ⟨⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩, hsF⟩
  filter_upwards [hae] with s ⟨hs, hsF⟩
  exact hg s hs hsF

-- Global existence of continuous linear ODE solutions on [a, b] via Picard iteration
private lemma linear_ode_exists {d : ℕ} {a b : ℝ} {L : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hab : a ≤ b) (hL_cont : ∀ i j, ContinuousOn (fun s => L s i j) (Icc a b))
    (x₀ : Fin d → ℝ) :
    ∃ x : ℝ → Fin d → ℝ,
      x a = x₀ ∧
      (∀ i, ContinuousOn (fun s => x s i) (Icc a b)) ∧
      (∀ s ∈ Ioo a b, ∀ i, HasDerivAt (fun r => x r i) ((L s *ᵥ x s) i) s) := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨fun _ => x₀, by ext i; exact Fin.elim0 i, fun i => Fin.elim0 i,
      fun _ _ i => Fin.elim0 i⟩
  have hsum_cont : ContinuousOn (fun s => ∑ i : Fin d, ∑ j : Fin d, |L s i j|) (Icc a b) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hL_cont i j).abs
  obtain ⟨smax, _, hsmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hsum_cont
  let C : ℝ := 1 + ∑ i : Fin d, ∑ j : Fin d, |L smax i j|
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |L smax i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  have hL_bound : ∀ s ∈ Icc a b, ∀ v : Fin d → ℝ, ∀ B : ℝ, 0 ≤ B →
      (∀ j, |v j| ≤ B) → ∀ i, |(L s *ᵥ v) i| ≤ C * B := by
    intro s hs v B hB hv i
    calc |(L s *ᵥ v) i|
        = |∑ j : Fin d, L s i j * v j| := rfl
      _ ≤ ∑ j : Fin d, |L s i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |L s i j| * |v j| := by simp [abs_mul]
      _ ≤ ∑ j : Fin d, |L s i j| * B :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
      _ = (∑ j : Fin d, |L s i j|) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ r : Fin d, ∑ j : Fin d, |L s r j|) * B :=
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun r : Fin d => ∑ j : Fin d, |L s r j|)
              (fun r _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)) hB
      _ ≤ C * B := by
          apply mul_le_mul_of_nonneg_right _ hB
          have : ∑ r : Fin d, ∑ j : Fin d, |L s r j| ≤
              ∑ r : Fin d, ∑ j : Fin d, |L smax r j| := hsmax hs
          linarith
  let M : ℝ := 1 + ∑ j : Fin d, |x₀ j|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ j : Fin d, |x₀ j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  have hx0_le : ∀ j, |x₀ j| ≤ M := by
    intro j
    have h1 := Finset.single_le_sum (fun r _ => abs_nonneg (x₀ r)) (Finset.mem_univ j)
    linarith
  let pic : (ℝ → Fin d → ℝ) → (ℝ → Fin d → ℝ) :=
    fun y s i => x₀ i + ∫ τ in a..s, (L τ *ᵥ y τ) i
  let seq : ℕ → ℝ → Fin d → ℝ := fun n => Nat.rec (fun _ => x₀) (fun _ y => pic y) n
  have hseq_cont : ∀ n i, ContinuousOn (fun s => seq n s i) (Icc a b) := by
    intro n
    induction n with
    | zero => intro i; exact continuousOn_const
    | succ n ih =>
      intro i
      have hint_cont : ContinuousOn (fun τ => (L τ *ᵥ seq n τ) i) (Icc a b) := by
        have h := continuousOn_finsetSum (s := Finset.univ) fun j _ => (hL_cont i j).mul (ih j)
        exact h.congr fun τ _ => by simp [mulVec, dotProduct]
      have hprim : ContinuousOn (fun s => ∫ τ in a..s, (L τ *ᵥ seq n τ) i) (Icc a b) := by
        have hprim' := intervalIntegral.continuousOn_primitive_interval'
          (μ := volume) (a := a) (b₁ := a) (b₂ := b)
          (hint_cont.intervalIntegrable_of_Icc (μ := volume) hab)
          (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
        simpa [uIcc_of_le hab] using hprim'
      exact continuousOn_const.add hprim
  have hdiff_bound : ∀ n, ∀ s ∈ Icc a b, ∀ i,
      |seq (n + 1) s i - seq n s i| ≤ M * (C * (s - a)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro s hs i
      have hsub : seq (0 + 1) s i - seq 0 s i = ∫ τ in a..s, (L τ *ᵥ x₀) i := by
        simp [seq, pic]
      rw [hsub]
      have h2 : |∫ τ in a..s, (L τ *ᵥ x₀) i| ≤ ∫ τ in a..s, C * M := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le hs.1
          (f := fun τ => (L τ *ᵥ x₀) i) (g := fun _ => C * M)
          (by
            filter_upwards with τ hτ
            rw [Real.norm_eq_abs]
            exact hL_bound τ ⟨hτ.1.le, le_trans hτ.2 hs.2⟩ x₀ M hM_pos.le hx0_le i)
          (intervalIntegrable_const (μ := volume))
        simpa [Real.norm_eq_abs] using hle
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      have hpow : M * (C * (s - a)) ^ (0 + 1) / (Nat.factorial (0 + 1) : ℝ) = (s - a) * (C * M) := by
        norm_num; ring
      rw [hpow]
      exact h2
    | succ n ih =>
      intro s hs i
      have hc1 : ContinuousOn (fun τ => (L τ *ᵥ seq (n + 1) τ) i) (Icc a s) :=
        ((continuousOn_finsetSum (s := Finset.univ) fun j _ =>
          (hL_cont i j).mul (hseq_cont (n + 1) j)).mono (Icc_subset_Icc_right hs.2)).congr
          fun τ _ => by simp [mulVec, dotProduct]
      have hc0 : ContinuousOn (fun τ => (L τ *ᵥ seq n τ) i) (Icc a s) :=
        ((continuousOn_finsetSum (s := Finset.univ) fun j _ =>
          (hL_cont i j).mul (hseq_cont n j)).mono (Icc_subset_Icc_right hs.2)).congr
          fun τ _ => by simp [mulVec, dotProduct]
      have hsub : seq (n + 2) s i - seq (n + 1) s i =
          ∫ τ in a..s, (L τ *ᵥ (seq (n + 1) τ - seq n τ)) i := by
        change (x₀ i + ∫ τ in a..s, (L τ *ᵥ seq (n + 1) τ) i) -
          (x₀ i + ∫ τ in a..s, (L τ *ᵥ seq n τ) i) = _
        rw [add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hs.1)
            (hc0.intervalIntegrable_of_Icc hs.1)]
        congr 1; ext τ
        simp [mulVec_sub]
      rw [hsub]
      let g : ℝ → ℝ := fun τ => C * (M * (C * (τ - a)) ^ (n + 1) / ((n + 1).factorial : ℝ))
      have hg_cont : Continuous g := by fun_prop
      have hle := intervalIntegral.norm_integral_le_of_norm_le hs.1
        (f := fun τ => (L τ *ᵥ (seq (n + 1) τ - seq n τ)) i) (g := g)
        (by
          filter_upwards with τ hτ
          rw [Real.norm_eq_abs]
          have hτa : 0 ≤ τ - a := sub_nonneg.mpr hτ.1.le
          have hB : 0 ≤ M * (C * (τ - a)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            positivity
          exact hL_bound τ ⟨hτ.1.le, le_trans hτ.2 hs.2⟩ _ _ hB
            (fun j => ih τ ⟨hτ.1.le, le_trans hτ.2 hs.2⟩ j) i)
        (hg_cont.intervalIntegrable (μ := volume) a s)
      have hcalc : ∫ τ in a..s, g τ =
          M * (C * (s - a)) ^ (n + 2) / ((n + 2).factorial : ℝ) := by
        let G : ℝ → ℝ := fun τ => M * (C * (τ - a)) ^ (n + 2) / ((n + 2).factorial : ℝ)
        have hderiv : ∀ τ, HasDerivAt G (g τ) τ := by
          intro τ
          have h1 : HasDerivAt (fun r => C * (r - a)) C τ :=
            (((hasDerivAt_id τ).sub_const a).const_mul C).congr_deriv (by ring)
          have h2 := h1.pow (n + 2)
          refine ((h2.const_mul M).div_const ((n + 2).factorial : ℝ)).congr_deriv ?_
          dsimp only [g]
          rw [Nat.factorial_succ]
          push_cast
          have hfac : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
          have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hfac, hn2]
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hderiv τ)
          (hg_cont.intervalIntegrable (μ := volume) a s)]
        simp [G]
      rw [hcalc] at hle
      simpa [Real.norm_eq_abs] using hle
  let term : ℕ → ℝ → Fin d → ℝ := fun n s i => seq (n + 1) s i - seq n s i
  let u : ℕ → ℝ := fun n => M * (C * (b - a)) ^ (n + 1) / ((n + 1).factorial : ℝ)
  have hu_sum : Summable u := by
    have h1 := (Real.summable_pow_div_factorial (C * (b - a))).comp_injective Nat.succ_injective
    simpa [u, Function.comp_def, mul_div_assoc] using h1.mul_left M
  have hunif : ∀ i, TendstoUniformlyOn
      (fun N s => ∑ n ∈ Finset.range N, term n s i)
      (fun s => ∑' n, term n s i) atTop (Icc a b) := by
    intro i
    apply tendstoUniformlyOn_tsum_nat hu_sum
    intro n s hs
    rw [Real.norm_eq_abs]
    have hle1 : |term n s i| ≤ M * (C * (s - a)) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
      hdiff_bound n s hs i
    have hle2 : (C * (s - a)) ^ (n + 1) ≤ (C * (b - a)) ^ (n + 1) := by
      apply pow_le_pow_left₀ (mul_nonneg hC_pos.le (sub_nonneg.mpr hs.1))
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) hC_pos.le
    exact le_trans hle1 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle2 hM_pos.le) (by positivity))
  let x : ℝ → Fin d → ℝ := fun s i => x₀ i + ∑' n, term n s i
  have htel : ∀ N s i, x₀ i + ∑ n ∈ Finset.range N, term n s i = seq N s i := by
    intro N s i
    induction N with
    | zero => simp [seq]
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      simp [term]
  have hx_unif : ∀ i, TendstoUniformlyOn (fun N s => seq N s i) (fun s => x s i) atTop (Icc a b) := by
    intro i
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hunif i) ε hε] with N hN s hs
    have h := hN s hs
    rw [← htel N s i]
    simpa [x, Real.dist_eq, add_sub_add_left_eq_sub] using h
  have hx_cont : ∀ i, ContinuousOn (fun s => x s i) (Icc a b) := fun i =>
    (hx_unif i).continuousOn
      ((Filter.Eventually.of_forall (f := atTop) fun N => hseq_cont N i).frequently)
  have hx_eq : ∀ s ∈ Icc a b, ∀ i, x s i = x₀ i + ∫ τ in a..s, (L τ *ᵥ x τ) i := by
    intro s hs i
    have hlhs : Tendsto (fun N => seq (N + 1) s i) atTop (nhds (x s i)) :=
      ((hx_unif i).tendsto_at hs).comp (tendsto_add_atTop_nat 1)
    have hrhs_int : Tendsto (fun N => ∫ τ in a..s, (L τ *ᵥ seq N τ) i) atTop
        (nhds (∫ τ in a..s, (L τ *ᵥ x τ) i)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlen : 0 < 1 + C * (s - a) := by
        have := mul_nonneg hC_pos.le (sub_nonneg.mpr hs.1); linarith
      let δ : ℝ := ε / (1 + C * (s - a))
      have hδ : 0 < δ := div_pos hε hlen
      have hN_all : ∀ᶠ N in atTop, ∀ j : Fin d, ∀ τ ∈ Icc a b, |seq N τ j - x τ j| < δ := by
        rw [Filter.eventually_all]
        intro j
        have hu := Metric.tendstoUniformlyOn_iff.mp (hx_unif j) δ hδ
        filter_upwards [hu] with N hN τ hτ
        simpa [Real.dist_eq, abs_sub_comm] using hN τ hτ
      obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hN_all
      refine ⟨N0, fun N hN => ?_⟩
      have hcN : ContinuousOn (fun τ => (L τ *ᵥ seq N τ) i) (Icc a s) :=
        ((continuousOn_finsetSum (s := Finset.univ) fun j _ =>
          (hL_cont i j).mul (hseq_cont N j)).mono (Icc_subset_Icc_right hs.2)).congr
          fun τ _ => by simp [mulVec, dotProduct]
      have hcx : ContinuousOn (fun τ => (L τ *ᵥ x τ) i) (Icc a s) :=
        ((continuousOn_finsetSum (s := Finset.univ) fun j _ =>
          (hL_cont i j).mul (hx_cont j)).mono (Icc_subset_Icc_right hs.2)).congr
          fun τ _ => by simp [mulVec, dotProduct]
      rw [Real.dist_eq, ← intervalIntegral.integral_sub
        (hcN.intervalIntegrable_of_Icc hs.1) (hcx.intervalIntegrable_of_Icc hs.1)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le hs.1
        (f := fun τ => (L τ *ᵥ seq N τ) i - (L τ *ᵥ x τ) i)
        (g := fun _ => C * δ)
        (by
          filter_upwards with τ hτ
          rw [Real.norm_eq_abs, show (L τ *ᵥ seq N τ) i - (L τ *ᵥ x τ) i =
            (L τ *ᵥ (seq N τ - x τ)) i by simp [mulVec_sub]]
          exact hL_bound τ ⟨hτ.1.le, le_trans hτ.2 hs.2⟩ _ δ hδ.le
            (fun j => (hN0 N hN j τ ⟨hτ.1.le, le_trans hτ.2 hs.2⟩).le) i)
        (intervalIntegrable_const (μ := volume))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hlt : (s - a) * (C * δ) < ε := by
        calc (s - a) * (C * δ) = (C * (s - a)) * δ := by ring
          _ < (1 + C * (s - a)) * δ := by nlinarith
          _ = ε := mul_div_cancel₀ ε hlen.ne'
      exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hle) hlt
    have hrhs : Tendsto (fun N => seq (N + 1) s i) atTop
        (nhds (x₀ i + ∫ τ in a..s, (L τ *ᵥ x τ) i)) := by
      simpa [seq, pic] using hrhs_int.const_add (x₀ i)
    exact tendsto_nhds_unique hlhs hrhs
  refine ⟨x, ?_, hx_cont, ?_⟩
  · ext i
    have := hx_eq a (left_mem_Icc.mpr hab) i
    simpa using this
  · intro s hs i
    have hc : ContinuousOn (fun τ => (L τ *ᵥ x τ) i) (Icc a b) :=
      (continuousOn_finsetSum (s := Finset.univ) fun j _ =>
        (hL_cont i j).mul (hx_cont j)).congr fun τ _ => by simp [mulVec, dotProduct]
    have hftc : HasDerivAt (fun r => ∫ τ in a..r, (L τ *ᵥ x τ) i) ((L s *ᵥ x s) i) s := by
      have hnhds : Icc a b ∈ nhds s := Icc_mem_nhds hs.1 hs.2
      have hsm : StronglyMeasurableAtFilter (fun τ => (L τ *ᵥ x τ) i) (nhds s) volume :=
        ⟨Ioo a b, Ioo_mem_nhds hs.1 hs.2,
          (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      exact intervalIntegral.integral_hasDerivAt_right
        ((hc.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        hsm (hc.continuousAt hnhds)
    have hev : (fun r => x r i) =ᶠ[nhds s] (fun r => x₀ i + ∫ τ in a..r, (L τ *ᵥ x τ) i) :=
      Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) (fun r hr => hx_eq r hr i)
    exact (hftc.const_add (x₀ i)).congr_of_eventuallyEq hev

-- Entrywise product rule for xᵀ P x
private lemma hasDerivAt_quad {d : ℕ} {x x' : ℝ → Fin d → ℝ}
    {P P' : ℝ → Matrix (Fin d) (Fin d) ℝ} {s : ℝ}
    (hx : ∀ i, HasDerivAt (fun r => x r i) (x' s i) s)
    (hP : ∀ i j, HasDerivAt (fun r => P r i j) (P' s i j) s) :
    HasDerivAt (fun r => x r ⬝ᵥ (P r *ᵥ x r))
      (x' s ⬝ᵥ (P s *ᵥ x s) + x s ⬝ᵥ (P' s *ᵥ x s) + x s ⬝ᵥ (P s *ᵥ x' s)) s := by
  have heq : (fun r => x r ⬝ᵥ (P r *ᵥ x r)) =
      fun r => ∑ i : Fin d, ∑ j : Fin d, x r i * P r i j * x r j := by
    ext r
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [heq]
  have hd : HasDerivAt (fun r => ∑ i : Fin d, ∑ j : Fin d, x r i * P r i j * x r j)
      (∑ i : Fin d, ∑ j : Fin d,
        ((x' s i * P s i j + x s i * P' s i j) * x s j + x s i * P s i j * x' s j)) s := by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        ((hx i).mul (hP i j)).mul (hx j)
    exact h1
  convert hd using 1
  simp [dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib, add_mul, mul_assoc]

-- Entrywise product rule for tr(P S)
private lemma hasDerivAt_trace_mul {d : ℕ}
    {P P' S S' : ℝ → Matrix (Fin d) (Fin d) ℝ} {s : ℝ}
    (hP : ∀ i j, HasDerivAt (fun r => P r i j) (P' s i j) s)
    (hS : ∀ i j, HasDerivAt (fun r => S r i j) (S' s i j) s) :
    HasDerivAt (fun r => (P r * S r).trace) ((P' s * S s + P s * S' s).trace) s := by
  have heq : (fun r => (P r * S r).trace) =
      fun r => ∑ i : Fin d, ∑ j : Fin d, P r i j * S r j i := by
    ext r; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [heq]
  have hd : HasDerivAt (fun r => ∑ i : Fin d, ∑ j : Fin d, P r i j * S r j i)
      (∑ i : Fin d, ∑ j : Fin d, (P' s i j * S s j i + P s i j * S' s j i)) s :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hP i j).mul (hS j i)
  convert hd using 1
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib]

-- Pointwise completion-of-squares identities
private lemma h1_complete_square {d d₁ : ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} {B₁ : Matrix (Fin d) (Fin d₁) ℝ}
    {R₁ Q₁eq : Matrix (Fin d₁) (Fin d₁) ℝ}
    (hP : P.IsHermitian) (hR₁ : R₁.PosDef)
    (x : Fin d → ℝ) (Γ₁ : Fin d₁ → ℝ) (Sig₁ : Matrix (Fin d₁) (Fin d₁) ℝ) :
    let Γ₁s := -(R₁⁻¹ * B₁ᵀ * P) *ᵥ x
    2 * (x ⬝ᵥ (P *ᵥ (B₁ *ᵥ Γ₁))) + Γ₁ ⬝ᵥ (R₁ *ᵥ Γ₁) + (Q₁eq * Sig₁).trace =
      -(x ⬝ᵥ ((P * B₁ * R₁⁻¹ * B₁ᵀ * P) *ᵥ x)) +
      (Γ₁ - Γ₁s) ⬝ᵥ (R₁ *ᵥ (Γ₁ - Γ₁s)) + (Q₁eq * Sig₁).trace := by
  intro Γ₁s
  have hRΓ : R₁ *ᵥ Γ₁s = -(B₁ᵀ *ᵥ (P *ᵥ x)) := by
    dsimp only [Γ₁s]
    rw [Matrix.neg_mulVec, mulVec_neg, mulVec_mulVec]
    rw [show R₁ * (R₁⁻¹ * B₁ᵀ * P) = (R₁ * R₁⁻¹) * (B₁ᵀ * P) by simp [Matrix.mul_assoc]]
    rw [posDef_mul_inv hR₁, Matrix.one_mul, ← mulVec_mulVec]
  have hcross : Γ₁ ⬝ᵥ (R₁ *ᵥ Γ₁s) = -(x ⬝ᵥ (P *ᵥ (B₁ *ᵥ Γ₁))) := by
    rw [hRΓ, dotProduct_neg]
    congr 1
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      dotProduct_comm (B₁ *ᵥ Γ₁), dot_mulVec_sym hP, dotProduct_comm]
  have hself : Γ₁s ⬝ᵥ (R₁ *ᵥ Γ₁s) = x ⬝ᵥ ((P * B₁ * R₁⁻¹ * B₁ᵀ * P) *ᵥ x) := by
    rw [hRΓ, dotProduct_neg]
    dsimp only [Γ₁s]
    rw [Matrix.neg_mulVec, neg_dotProduct, neg_neg]
    have h1 : ((R₁⁻¹ * B₁ᵀ * P) *ᵥ x) ⬝ᵥ (B₁ᵀ *ᵥ (P *ᵥ x)) =
        (B₁ *ᵥ ((R₁⁻¹ * B₁ᵀ * P) *ᵥ x)) ⬝ᵥ (P *ᵥ x) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    rw [h1, dotProduct_comm]
    have h2 : (P *ᵥ x) ⬝ᵥ (B₁ *ᵥ ((R₁⁻¹ * B₁ᵀ * P) *ᵥ x)) =
        x ⬝ᵥ (P *ᵥ (B₁ *ᵥ ((R₁⁻¹ * B₁ᵀ * P) *ᵥ x))) := by
      rw [dotProduct_comm, dot_mulVec_sym hP]
    rw [h2]; simp [mulVec_mulVec, Matrix.mul_assoc]
  have hexp : (Γ₁ - Γ₁s) ⬝ᵥ (R₁ *ᵥ (Γ₁ - Γ₁s)) =
      Γ₁ ⬝ᵥ (R₁ *ᵥ Γ₁) - 2 * (Γ₁ ⬝ᵥ (R₁ *ᵥ Γ₁s)) + Γ₁s ⬝ᵥ (R₁ *ᵥ Γ₁s) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, dot_mulVec_sym hR₁.1 Γ₁s Γ₁]
    ring
  linarith

private lemma h2_complete_square {d d₂ : ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} {B₂ : Matrix (Fin d) (Fin d₂) ℝ}
    {R₂ Q₂eq : Matrix (Fin d₂) (Fin d₂) ℝ} {lam γ₂ : ℝ}
    (hP : P.IsHermitian) (hR₂ : R₂.PosDef) (hlam : 0 ≤ lam)
    (x : Fin d → ℝ) (Γ₂ : Fin d₂ → ℝ) (Sig₂ : Matrix (Fin d₂) (Fin d₂) ℝ) :
    let Reff := R₂ + lam • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)
    let Γ₂s := (Reff⁻¹ * B₂ᵀ * P) *ᵥ x
    2 * (x ⬝ᵥ (P *ᵥ (B₂ *ᵥ Γ₂))) - Γ₂ ⬝ᵥ (R₂ *ᵥ Γ₂) + (Q₂eq * Sig₂).trace +
      lam * (γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂ ⬝ᵥ Γ₂ - Sig₂.trace) =
      x ⬝ᵥ ((P * B₂ * Reff⁻¹ * B₂ᵀ * P) *ᵥ x) + lam * γ₂ ^ 2 * (x ⬝ᵥ x) -
      (Γ₂ - Γ₂s) ⬝ᵥ (Reff *ᵥ (Γ₂ - Γ₂s)) +
      ((Q₂eq - lam • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)) * Sig₂).trace := by
  intro Reff Γ₂s
  have hReff : Reff.PosDef := posDef_smul_one_add hR₂ hlam
  have hRΓ : Reff *ᵥ Γ₂s = B₂ᵀ *ᵥ (P *ᵥ x) := by
    dsimp only [Γ₂s]
    rw [mulVec_mulVec]
    rw [show Reff * (Reff⁻¹ * B₂ᵀ * P) = (Reff * Reff⁻¹) * (B₂ᵀ * P) by simp [Matrix.mul_assoc]]
    rw [posDef_mul_inv hReff, Matrix.one_mul, ← mulVec_mulVec]
  have hcross : Γ₂ ⬝ᵥ (Reff *ᵥ Γ₂s) = x ⬝ᵥ (P *ᵥ (B₂ *ᵥ Γ₂)) := by
    rw [hRΓ, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      dotProduct_comm (B₂ *ᵥ Γ₂), dot_mulVec_sym hP, dotProduct_comm]
  have hself : Γ₂s ⬝ᵥ (Reff *ᵥ Γ₂s) = x ⬝ᵥ ((P * B₂ * Reff⁻¹ * B₂ᵀ * P) *ᵥ x) := by
    rw [hRΓ]
    dsimp only [Γ₂s]
    have h1 : ((Reff⁻¹ * B₂ᵀ * P) *ᵥ x) ⬝ᵥ (B₂ᵀ *ᵥ (P *ᵥ x)) =
        (B₂ *ᵥ ((Reff⁻¹ * B₂ᵀ * P) *ᵥ x)) ⬝ᵥ (P *ᵥ x) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    rw [h1, dotProduct_comm]
    have h2 : (P *ᵥ x) ⬝ᵥ (B₂ *ᵥ ((Reff⁻¹ * B₂ᵀ * P) *ᵥ x)) =
        x ⬝ᵥ (P *ᵥ (B₂ *ᵥ ((Reff⁻¹ * B₂ᵀ * P) *ᵥ x))) := by
      rw [dotProduct_comm, dot_mulVec_sym hP]
    rw [h2]; simp [mulVec_mulVec, Matrix.mul_assoc]
  have hexp : (Γ₂ - Γ₂s) ⬝ᵥ (Reff *ᵥ (Γ₂ - Γ₂s)) =
      Γ₂ ⬝ᵥ (Reff *ᵥ Γ₂) - 2 * (Γ₂ ⬝ᵥ (Reff *ᵥ Γ₂s)) + Γ₂s ⬝ᵥ (Reff *ᵥ Γ₂s) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, dot_mulVec_sym hReff.1 Γ₂s Γ₂]
    ring
  have hReff_dot : Γ₂ ⬝ᵥ (Reff *ᵥ Γ₂) = Γ₂ ⬝ᵥ (R₂ *ᵥ Γ₂) + lam * (Γ₂ ⬝ᵥ Γ₂) := by
    simp [Reff, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have htr_sub : ((Q₂eq - lam • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)) * Sig₂).trace =
      (Q₂eq * Sig₂).trace - lam * Sig₂.trace := by
    simp [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul]
  linarith

-- Standalone automatic PSD proof for GRDE solution P(t)
private lemma riccati_psd {d d₁ d₂ : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (B₁ : Matrix (Fin d) (Fin d₁) ℝ)
    (B₂ : Matrix (Fin d) (Fin d₂) ℝ)
    (Q Q_T : Matrix (Fin d) (Fin d) ℝ)
    (R₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
    (R₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (γ₂ t₀ T : ℝ)
    (P P' : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (lam₂ : ℝ → ℝ)
    (F : Finset ℝ)
    (hQ : Q.PosSemidef) (hQT : Q_T.PosSemidef) (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef)
    (hlam_nn : ∀ s, 0 ≤ lam₂ s)
    (hPsym : ∀ s ∈ Icc t₀ T, (P s).IsHermitian)
    (hPcont : ∀ i j, ContinuousOn (fun s => P s i j) (Icc t₀ T))
    (hPderiv : ∀ s ∈ Ioo t₀ T, s ∉ F → ∀ i j, HasDerivAt (fun r => P r i j) (P' s i j) s)
    (hPT : P T = Q_T)
    (hGRDE : ∀ s ∈ Ioo t₀ T, s ∉ F →
      -P' s = Aᵀ * P s + P s * A + Q -
        P s * B₁ * R₁⁻¹ * B₁ᵀ * P s +
        P s * B₂ * (R₂ + lam₂ s • (1 : Matrix (Fin d₂) (Fin d₂) ℝ))⁻¹ * B₂ᵀ * P s +
        lam₂ s • (γ₂ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) :
    ∀ t ∈ Icc t₀ T, (P t).PosSemidef := by
  intro t ht'
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hPsym t ht', fun x₀ => ?_⟩
  let K₁ : ℝ → Matrix (Fin d₁) (Fin d) ℝ := fun s => -(R₁⁻¹ * B₁ᵀ * P s)
  let L : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s => A + B₁ * K₁ s
  have hL_cont : ∀ i j, ContinuousOn (fun s => L s i j) (Icc t T) := by
    intro i j
    have hK_cont : ∀ a b, ContinuousOn (fun s => K₁ s a b) (Icc t T) := by
      intro a b
      have heq : (fun s => K₁ s a b) =
          fun s => -(∑ c : Fin d, (R₁⁻¹ * B₁ᵀ) a c * P s c b) := by
        ext s; change -(((R₁⁻¹ * B₁ᵀ) * P s) a b) = _; simp only [Matrix.mul_apply]
      rw [heq]
      exact (continuousOn_finsetSum (s := Finset.univ) fun c _ =>
        continuousOn_const.mul ((hPcont c b).mono (Icc_subset_Icc_left ht'.1))).neg
    have heq : (fun s => L s i j) = fun s => A i j + ∑ a : Fin d₁, B₁ i a * K₁ s a j := by
      ext s; simp [L, Matrix.mul_apply]
    rw [heq]
    exact continuousOn_const.add (continuousOn_finsetSum (s := Finset.univ) fun a _ =>
      continuousOn_const.mul (hK_cont a j))
  obtain ⟨x, hxa, hxcont, hxderiv⟩ := linear_ode_exists ht'.2 hL_cont x₀
  let f : ℝ → ℝ := fun s => x s ⬝ᵥ (P s *ᵥ x s)
  let f' : ℝ → ℝ := fun s =>
    (L s *ᵥ x s) ⬝ᵥ (P s *ᵥ x s) + x s ⬝ᵥ (P' s *ᵥ x s) + x s ⬝ᵥ (P s *ᵥ (L s *ᵥ x s))
  have hf_cont : ContinuousOn f (Icc t T) := by
    have heq : f = fun s => ∑ i : Fin d, ∑ j : Fin d, x s i * P s i j * x s j := by
      ext s; simp [f, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    rw [heq]
    exact continuousOn_finsetSum (s := Finset.univ) fun i _ =>
      continuousOn_finsetSum (s := Finset.univ) fun j _ =>
        ((hxcont i).mul ((hPcont i j).mono (Icc_subset_Icc_left ht'.1))).mul (hxcont j)
  have hf_le : f T ≤ f t := by
    refine le_of_hasDerivAt_nonpos_diff_finset (f := f) (f' := f') (F := F) ht'.2 hf_cont ?_
    intro s hs hsF
    have hsIoo : s ∈ Ioo t₀ T := ⟨lt_of_le_of_lt ht'.1 hs.1, hs.2⟩
    have hsIcc : s ∈ Icc t₀ T := Ioo_subset_Icc_self hsIoo
    refine ⟨hasDerivAt_quad (x := x) (x' := fun r => L r *ᵥ x r) (P := P) (P' := P')
      (fun i => hxderiv s hs i) (fun i j => hPderiv s hsIoo hsF i j), ?_⟩
    set Reff := R₂ + lam₂ s • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)
    set Prhs := Aᵀ * P s + P s * A + Q -
      P s * B₁ * R₁⁻¹ * B₁ᵀ * P s +
      P s * B₂ * Reff⁻¹ * B₂ᵀ * P s +
      lam₂ s • (γ₂ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
    have hP'eq : P' s = -Prhs := by
      have := congrArg Neg.neg (hGRDE s hsIoo hsF)
      simpa [Prhs, Reff] using this
    have hReff : Reff.PosDef := posDef_smul_one_add hR₂ (hlam_nn s)
    have hLsym : (L s *ᵥ x s) ⬝ᵥ (P s *ᵥ x s) + x s ⬝ᵥ (P s *ᵥ (L s *ᵥ x s)) =
        x s ⬝ᵥ (((L s)ᵀ * P s + P s * L s) *ᵥ x s) := by
      have ha : (L s *ᵥ x s) ⬝ᵥ (P s *ᵥ x s) = x s ⬝ᵥ (((L s)ᵀ * P s) *ᵥ x s) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
          dotProduct_comm, mulVec_mulVec]
      have hb : x s ⬝ᵥ (P s *ᵥ (L s *ᵥ x s)) = x s ⬝ᵥ ((P s * L s) *ᵥ x s) := by
        rw [mulVec_mulVec]
      rw [ha, hb, ← dotProduct_add, ← Matrix.add_mulVec]
    have hL1 : (L s)ᵀ * P s + P s * L s =
        Aᵀ * P s + P s * A - (2 : ℝ) • (P s * B₁ * R₁⁻¹ * B₁ᵀ * P s) := by
      have ha : (B₁ * K₁ s)ᵀ * P s = -(P s * B₁ * R₁⁻¹ * B₁ᵀ * P s) := by
        simp [K₁, Matrix.transpose_mul, herm_tr (hPsym s hsIcc),
          herm_tr (posDef_inv_isHerm hR₁), Matrix.mul_assoc]
      have hb : P s * (B₁ * K₁ s) = -(P s * B₁ * R₁⁻¹ * B₁ᵀ * P s) := by
        simp [K₁, Matrix.mul_assoc]
      simp only [L, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, ha, hb, two_smul]
      abel
    have hK1eq : (L s)ᵀ * P s + P s * L s - Prhs =
        -(Q + P s * B₁ * R₁⁻¹ * B₁ᵀ * P s +
          P s * B₂ * Reff⁻¹ * B₂ᵀ * P s +
          lam₂ s • (γ₂ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
      rw [hL1]; dsimp only [Prhs]; rw [two_smul]; abel
    have hB1 : x s ⬝ᵥ ((P s * B₁ * R₁⁻¹ * B₁ᵀ * P s) *ᵥ x s) =
        (B₁ᵀ *ᵥ (P s *ᵥ x s)) ⬝ᵥ (R₁⁻¹ *ᵥ (B₁ᵀ *ᵥ (P s *ᵥ x s))) := by
      calc x s ⬝ᵥ ((P s * B₁ * R₁⁻¹ * B₁ᵀ * P s) *ᵥ x s)
          = x s ⬝ᵥ (P s *ᵥ (B₁ *ᵥ (R₁⁻¹ *ᵥ (B₁ᵀ *ᵥ (P s *ᵥ x s))))) := by
            simp [mulVec_mulVec, Matrix.mul_assoc]
        _ = (P s *ᵥ x s) ⬝ᵥ (B₁ *ᵥ (R₁⁻¹ *ᵥ (B₁ᵀ *ᵥ (P s *ᵥ x s)))) := by
            rw [dot_mulVec_sym (hPsym s hsIcc), dotProduct_comm]
        _ = (B₁ᵀ *ᵥ (P s *ᵥ x s)) ⬝ᵥ (R₁⁻¹ *ᵥ (B₁ᵀ *ᵥ (P s *ᵥ x s))) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    have hB2 : x s ⬝ᵥ ((P s * B₂ * Reff⁻¹ * B₂ᵀ * P s) *ᵥ x s) =
        (B₂ᵀ *ᵥ (P s *ᵥ x s)) ⬝ᵥ (Reff⁻¹ *ᵥ (B₂ᵀ *ᵥ (P s *ᵥ x s))) := by
      calc x s ⬝ᵥ ((P s * B₂ * Reff⁻¹ * B₂ᵀ * P s) *ᵥ x s)
          = x s ⬝ᵥ (P s *ᵥ (B₂ *ᵥ (Reff⁻¹ *ᵥ (B₂ᵀ *ᵥ (P s *ᵥ x s))))) := by
            simp [mulVec_mulVec, Matrix.mul_assoc]
        _ = (P s *ᵥ x s) ⬝ᵥ (B₂ *ᵥ (Reff⁻¹ *ᵥ (B₂ᵀ *ᵥ (P s *ᵥ x s)))) := by
            rw [dot_mulVec_sym (hPsym s hsIcc), dotProduct_comm]
        _ = (B₂ᵀ *ᵥ (P s *ᵥ x s)) ⬝ᵥ (Reff⁻¹ *ᵥ (B₂ᵀ *ᵥ (P s *ᵥ x s))) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    have hf'_eq : f' s = -(x s ⬝ᵥ (Q *ᵥ x s) +
        (B₁ᵀ *ᵥ (P s *ᵥ x s)) ⬝ᵥ (R₁⁻¹ *ᵥ (B₁ᵀ *ᵥ (P s *ᵥ x s))) +
        (B₂ᵀ *ᵥ (P s *ᵥ x s)) ⬝ᵥ (Reff⁻¹ *ᵥ (B₂ᵀ *ᵥ (P s *ᵥ x s))) +
        lam₂ s * γ₂ ^ 2 * (x s ⬝ᵥ x s)) := by
      have hstep : f' s = x s ⬝ᵥ (((L s)ᵀ * P s + P s * L s - Prhs) *ᵥ x s) := by
        dsimp only [f']
        rw [hP'eq, show (L s *ᵥ x s) ⬝ᵥ (P s *ᵥ x s) + x s ⬝ᵥ (-Prhs *ᵥ x s) +
            x s ⬝ᵥ (P s *ᵥ (L s *ᵥ x s)) =
            ((L s *ᵥ x s) ⬝ᵥ (P s *ᵥ x s) + x s ⬝ᵥ (P s *ᵥ (L s *ᵥ x s))) -
            x s ⬝ᵥ (Prhs *ᵥ x s) by simp [Matrix.neg_mulVec, dotProduct_neg]; ring]
        rw [hLsym, ← dotProduct_sub, ← Matrix.sub_mulVec]
      rw [hstep, hK1eq, Matrix.neg_mulVec, dotProduct_neg]
      congr 1
      simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, mul_assoc]
      rw [hB1, hB2]
    rw [hf'_eq]
    have h1 : 0 ≤ x s ⬝ᵥ (Q *ᵥ x s) := by simpa using hQ.dotProduct_mulVec_nonneg (x s)
    have h2 : 0 ≤ (B₁ᵀ *ᵥ (P s *ᵥ x s)) ⬝ᵥ (R₁⁻¹ *ᵥ (B₁ᵀ *ᵥ (P s *ᵥ x s))) :=
      by simpa using (posDef_inv hR₁).posSemidef.dotProduct_mulVec_nonneg (B₁ᵀ *ᵥ (P s *ᵥ x s))
    have h3 : 0 ≤ (B₂ᵀ *ᵥ (P s *ᵥ x s)) ⬝ᵥ (Reff⁻¹ *ᵥ (B₂ᵀ *ᵥ (P s *ᵥ x s))) :=
      by simpa using (posDef_inv hReff).posSemidef.dotProduct_mulVec_nonneg (B₂ᵀ *ᵥ (P s *ᵥ x s))
    have h4 : 0 ≤ lam₂ s * γ₂ ^ 2 * (x s ⬝ᵥ x s) :=
      mul_nonneg (mul_nonneg (hlam_nn s) (sq_nonneg _)) (dotProduct_self_star_nonneg (x s))
    linarith
  have hT0 : 0 ≤ f T := by
    dsimp only [f]; rw [hPT]; simpa using hQT.dotProduct_mulVec_nonneg (x T)
  simpa [f, hxa] using le_trans hT0 hf_le

-- Standalone pointwise moment-Lyapunov decomposition
private lemma moment_decomp {d d₁ d₂ : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (B₁ : Matrix (Fin d) (Fin d₁) ℝ)
    (B₂ : Matrix (Fin d) (Fin d₂) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ)
    (R₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
    (R₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (γ₂ δ : ℝ)
    (P P' S : Matrix (Fin d) (Fin d) ℝ)
    (μ : ℝ)
    (M₁ : Matrix (Fin d) (Fin d₁) ℝ) (W₁ Sig₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
    (M₂ : Matrix (Fin d) (Fin d₂) ℝ) (W₂ Sig₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (hR₁ : R₁.PosDef) (hR₂ : R₂.PosDef) (hδ : 0 ≤ δ)
    (hPsym : P.IsHermitian) (hPpsd : P.PosSemidef)
    (hQ₁pd : (δ • (B₁ᵀ * P * B₁) + R₁).PosDef)
    (hup : (μ • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - (δ • (B₂ᵀ * P * B₂) - R₂)).PosSemidef)
    (hGRDE : -P' = Aᵀ * P + P * A + Q -
      P * B₁ * R₁⁻¹ * B₁ᵀ * P +
      P * B₂ * (R₂ + max 0 μ • (1 : Matrix (Fin d₂) (Fin d₂) ℝ))⁻¹ * B₂ᵀ * P +
      max 0 μ • (γ₂ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (hB1_psd : (fromBlocks S M₁ M₁ᵀ W₁).PosSemidef)
    (hB2_psd : (fromBlocks S M₂ M₂ᵀ W₂).PosSemidef)
    (hSig1 : Sig₁.PosSemidef) (hSig2 : Sig₂.PosSemidef)
    (hcap2 : W₂.trace + Sig₂.trace ≤ γ₂ ^ 2 * S.trace) :
    let Q₁eq := δ • (B₁ᵀ * P * B₁) + R₁
    let Q₂eq := δ • (B₂ᵀ * P * B₂) - R₂
    let lam := max 0 μ
    let Reff := R₂ + lam • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)
    let K₁ := -(R₁⁻¹ * B₁ᵀ * P)
    let K₂ := Reff⁻¹ * B₂ᵀ * P
    let S_rhs := A * S + S * Aᵀ + B₁ * M₁ᵀ + M₁ * B₁ᵀ + B₂ * M₂ᵀ + M₂ * B₂ᵀ +
      δ • (B₁ * Sig₁ * B₁ᵀ + B₂ * Sig₂ * B₂ᵀ)
    let h_mom := (Q * S).trace + (R₁ * W₁).trace + (R₁ * Sig₁).trace -
      (R₂ * W₂).trace - (R₂ * Sig₂).trace
    let T₁ := (R₁ * (K₁ * S * K₁ᵀ - K₁ * M₁ - M₁ᵀ * K₁ᵀ + W₁)).trace + (Q₁eq * Sig₁).trace
    let T₂ := -((Reff * (K₂ * S * K₂ᵀ - K₂ * M₂ - M₂ᵀ * K₂ᵀ + W₂)).trace) -
      ((lam • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq) * Sig₂).trace -
      lam * (γ₂ ^ 2 * S.trace - W₂.trace - Sig₂.trace)
    h_mom + (P' * S + P * S_rhs).trace = T₁ + T₂ ∧ 0 ≤ T₁ ∧ T₂ ≤ 0 := by
  intro Q₁eq Q₂eq lam Reff K₁ K₂ S_rhs h_mom T₁ T₂
  have _ := hδ
  have _ := hPpsd
  have hlam_nn : 0 ≤ lam := le_max_left 0 μ
  have hReff : Reff.PosDef := posDef_smul_one_add hR₂ hlam_nn
  have hP'eq : P' = -(Aᵀ * P + P * A + Q -
      P * B₁ * R₁⁻¹ * B₁ᵀ * P +
      P * B₂ * Reff⁻¹ * B₂ᵀ * P +
      lam • (γ₂ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    have := congrArg Neg.neg hGRDE; simpa [Reff, lam] using this
  have hsym_A : (P * (A * S + S * Aᵀ)).trace = ((Aᵀ * P + P * A) * S).trace := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.add_mul, Matrix.trace_add]
    have h1 : (P * (S * Aᵀ)).trace = (Aᵀ * P * S).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [h1, Matrix.mul_assoc P A S, Matrix.mul_assoc Aᵀ P S]; ring
  have hsym_B1 : (P * (B₁ * M₁ᵀ + M₁ * B₁ᵀ)).trace = 2 * (P * B₁ * M₁ᵀ).trace := by
    rw [Matrix.mul_add, Matrix.trace_add]
    have h1 : (P * (M₁ * B₁ᵀ)).trace = (P * (B₁ * M₁ᵀ)).trace := by
      rw [← trace_transpose_real (P * (M₁ * B₁ᵀ))]
      have htr : (P * (M₁ * B₁ᵀ))ᵀ = B₁ * M₁ᵀ * P := by
        simp [Matrix.transpose_mul, herm_tr hPsym, Matrix.mul_assoc]
      rw [htr, Matrix.trace_mul_comm]
    rw [h1, ← Matrix.mul_assoc]; ring
  have hsym_B2 : (P * (B₂ * M₂ᵀ + M₂ * B₂ᵀ)).trace = 2 * (P * B₂ * M₂ᵀ).trace := by
    rw [Matrix.mul_add, Matrix.trace_add]
    have h1 : (P * (M₂ * B₂ᵀ)).trace = (P * (B₂ * M₂ᵀ)).trace := by
      rw [← trace_transpose_real (P * (M₂ * B₂ᵀ))]
      have htr : (P * (M₂ * B₂ᵀ))ᵀ = B₂ * M₂ᵀ * P := by
        simp [Matrix.transpose_mul, herm_tr hPsym, Matrix.mul_assoc]
      rw [htr, Matrix.trace_mul_comm]
    rw [h1, ← Matrix.mul_assoc]; ring
  have hsym_diff : (P * (δ • (B₁ * Sig₁ * B₁ᵀ + B₂ * Sig₂ * B₂ᵀ))).trace =
      δ * (B₁ᵀ * P * B₁ * Sig₁).trace + δ * (B₂ᵀ * P * B₂ * Sig₂).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add, Matrix.trace_add]
    have h1 : (P * (B₁ * Sig₁ * B₁ᵀ)).trace = (B₁ᵀ * P * B₁ * Sig₁).trace := by
      rw [show P * (B₁ * Sig₁ * B₁ᵀ) = (P * B₁ * Sig₁) * B₁ᵀ by simp [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
    have h2 : (P * (B₂ * Sig₂ * B₂ᵀ)).trace = (B₂ᵀ * P * B₂ * Sig₂).trace := by
      rw [show P * (B₂ * Sig₂ * B₂ᵀ) = (P * B₂ * Sig₂) * B₂ᵀ by simp [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
    rw [h1, h2]; ring
  have hR1K1 : R₁ * K₁ = -(B₁ᵀ * P) := by
    dsimp only [K₁]
    rw [Matrix.mul_neg, show R₁ * (R₁⁻¹ * B₁ᵀ * P) = (R₁ * R₁⁻¹) * (B₁ᵀ * P) by
      simp [Matrix.mul_assoc], posDef_mul_inv hR₁, Matrix.one_mul]
  have hR2K2 : Reff * K₂ = B₂ᵀ * P := by
    dsimp only [K₂]
    rw [show Reff * (Reff⁻¹ * B₂ᵀ * P) = (Reff * Reff⁻¹) * (B₂ᵀ * P) by
      simp [Matrix.mul_assoc], posDef_mul_inv hReff, Matrix.one_mul]
  have hT1_exp : (R₁ * (K₁ * S * K₁ᵀ - K₁ * M₁ - M₁ᵀ * K₁ᵀ + W₁)).trace =
      (P * B₁ * R₁⁻¹ * B₁ᵀ * P * S).trace + 2 * (P * B₁ * M₁ᵀ).trace + (R₁ * W₁).trace := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub]
    have ha : (R₁ * (K₁ * S * K₁ᵀ)).trace = (P * B₁ * R₁⁻¹ * B₁ᵀ * P * S).trace := by
      rw [show R₁ * (K₁ * S * K₁ᵀ) = (R₁ * K₁ * S) * K₁ᵀ by simp [Matrix.mul_assoc],
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR1K1]
      simp [K₁, Matrix.transpose_mul, herm_tr hPsym, herm_tr (posDef_inv_isHerm hR₁),
        Matrix.mul_assoc]
    have hb : (R₁ * (K₁ * M₁)).trace = -(P * B₁ * M₁ᵀ).trace := by
      rw [← Matrix.mul_assoc, hR1K1, Matrix.neg_mul, Matrix.trace_neg]; congr 1
      rw [← trace_transpose_real (B₁ᵀ * P * M₁)]
      simp [Matrix.transpose_mul, herm_tr hPsym, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
    have hc : (R₁ * (M₁ᵀ * K₁ᵀ)).trace = -(P * B₁ * M₁ᵀ).trace := by
      rw [← trace_transpose_real (R₁ * (M₁ᵀ * K₁ᵀ))]
      have htr : (R₁ * (M₁ᵀ * K₁ᵀ))ᵀ = (K₁ * M₁) * R₁ := by
        simp [Matrix.transpose_mul, herm_tr hR₁.1, Matrix.mul_assoc]
      rw [htr, Matrix.trace_mul_comm, hb]
    rw [ha, hb, hc]; ring
  have hT2_exp : (Reff * (K₂ * S * K₂ᵀ - K₂ * M₂ - M₂ᵀ * K₂ᵀ + W₂)).trace =
      (P * B₂ * Reff⁻¹ * B₂ᵀ * P * S).trace - 2 * (P * B₂ * M₂ᵀ).trace +
      (R₂ * W₂).trace + lam * W₂.trace := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub]
    have ha : (Reff * (K₂ * S * K₂ᵀ)).trace = (P * B₂ * Reff⁻¹ * B₂ᵀ * P * S).trace := by
      rw [show Reff * (K₂ * S * K₂ᵀ) = (Reff * K₂ * S) * K₂ᵀ by simp [Matrix.mul_assoc],
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR2K2]
      simp [K₂, Matrix.transpose_mul, herm_tr hPsym, herm_tr (posDef_inv_isHerm hReff),
        Matrix.mul_assoc]
    have hb : (Reff * (K₂ * M₂)).trace = (P * B₂ * M₂ᵀ).trace := by
      rw [← Matrix.mul_assoc, hR2K2, ← trace_transpose_real (B₂ᵀ * P * M₂)]
      simp [Matrix.transpose_mul, herm_tr hPsym, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
    have hc : (Reff * (M₂ᵀ * K₂ᵀ)).trace = (P * B₂ * M₂ᵀ).trace := by
      rw [← trace_transpose_real (Reff * (M₂ᵀ * K₂ᵀ))]
      have htr : (Reff * (M₂ᵀ * K₂ᵀ))ᵀ = (K₂ * M₂) * Reff := by
        simp [Matrix.transpose_mul, herm_tr hReff.1, Matrix.mul_assoc]
      rw [htr, Matrix.trace_mul_comm, hb]
    have hd : (Reff * W₂).trace = (R₂ * W₂).trace + lam * W₂.trace := by
      simp [Reff, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul]
    rw [ha, hb, hc, hd]; ring
  have hQ1_tr : (Q₁eq * Sig₁).trace = δ * (B₁ᵀ * P * B₁ * Sig₁).trace + (R₁ * Sig₁).trace := by
    simp [Q₁eq, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul]
  have hQ2_tr : ((lam • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq) * Sig₂).trace =
      lam * Sig₂.trace - δ * (B₂ᵀ * P * B₂ * Sig₂).trace + (R₂ * Sig₂).trace := by
    simp [Q₂eq, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_smul]; ring
  have hPrhs_tr : (P' * S).trace =
      -((Aᵀ * P + P * A) * S).trace - (Q * S).trace +
      (P * B₁ * R₁⁻¹ * B₁ᵀ * P * S).trace -
      (P * B₂ * Reff⁻¹ * B₂ᵀ * P * S).trace -
      lam * (γ₂ ^ 2 * S.trace) := by
    rw [hP'eq, Matrix.neg_mul, Matrix.trace_neg]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  have hS_tr : (P * S_rhs).trace =
      ((Aᵀ * P + P * A) * S).trace +
      2 * (P * B₁ * M₁ᵀ).trace + 2 * (P * B₂ * M₂ᵀ).trace +
      δ * (B₁ᵀ * P * B₁ * Sig₁).trace + δ * (B₂ᵀ * P * B₂ * Sig₂).trace := by
    have hgr : S_rhs = (A * S + S * Aᵀ) + (B₁ * M₁ᵀ + M₁ * B₁ᵀ) +
        (B₂ * M₂ᵀ + M₂ * B₂ᵀ) + δ • (B₁ * Sig₁ * B₁ᵀ + B₂ * Sig₂ * B₂ᵀ) := by
      dsimp only [S_rhs]; abel
    rw [hgr, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      hsym_A, hsym_B1, hsym_B2, hsym_diff]; ring
  have hup_lam : (lam • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq).PosSemidef := by
    have heq : lam • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq =
        (lam - μ) • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) +
        (μ • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq) := by
      rw [sub_smul]; abel
    rw [heq]
    exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (le_max_right 0 μ))).add hup
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [h_mom, T₁, T₂]
    rw [Matrix.trace_add, hPrhs_tr, hS_tr, hT1_exp, hT2_exp, hQ1_tr, hQ2_tr]
    ring
  · exact add_nonneg (psd_trace_mul_nonneg hR₁.posSemidef (psd_block_quad K₁ hB1_psd))
      (psd_trace_mul_nonneg hQ₁pd.posSemidef hSig1)
  · have h1 := psd_trace_mul_nonneg hReff.posSemidef (psd_block_quad K₂ hB2_psd)
    have h2 := psd_trace_mul_nonneg hup_lam hSig2
    have h3 : 0 ≤ lam * (γ₂ ^ 2 * S.trace - W₂.trace - Sig₂.trace) :=
      mul_nonneg hlam_nn (by linarith only [hcap2])
    dsimp only [T₂]
    linarith only [h1, h2, h3]

-- Main theorem proof
private lemma main_theorem :
    ∀ (d d₁ d₂ : ℕ)
      (A : Matrix (Fin d) (Fin d) ℝ)
      (B₁ : Matrix (Fin d) (Fin d₁) ℝ)
      (B₂ : Matrix (Fin d) (Fin d₂) ℝ)
      (Q Q_T : Matrix (Fin d) (Fin d) ℝ)
      (R₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
      (R₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
      (γ₁ γ₂ t₀ T : ℝ)
      (δ_π : ℝ → ℝ)
      (P P' : ℝ → Matrix (Fin d) (Fin d) ℝ)
      (μ₂ : ℝ → ℝ)
      (v₂ : ℝ → Fin d₂ → ℝ)
      (F : Finset ℝ),
      Q.PosSemidef → Q_T.PosSemidef → R₁.PosDef → R₂.PosDef →
      0 < γ₁ → 0 < γ₂ → t₀ ≤ T →
      (∀ t ∈ Set.Icc t₀ T, 0 ≤ δ_π t) →
      (∀ t ∈ Set.Icc t₀ T, (P t).IsHermitian) →
      (∀ i j, ContinuousOn (fun t => P t i j) (Set.Icc t₀ T)) →
      (∀ t ∈ Set.Ioo t₀ T, t ∉ F →
        ∀ i j, HasDerivAt (fun s => P s i j) (P' t i j) t) →
      P T = Q_T →
      let Q₁eq : ℝ → Matrix (Fin d₁) (Fin d₁) ℝ :=
        fun t => δ_π t • (B₁ᵀ * P t * B₁) + R₁
      let Q₂eq : ℝ → Matrix (Fin d₂) (Fin d₂) ℝ :=
        fun t => δ_π t • (B₂ᵀ * P t * B₂) - R₂
      let lam₂ : ℝ → ℝ := fun t => max 0 (μ₂ t)
      let R₂eff : ℝ → Matrix (Fin d₂) (Fin d₂) ℝ :=
        fun t => R₂ + lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)
      let K₁ : ℝ → Matrix (Fin d₁) (Fin d) ℝ :=
        fun t => -(R₁⁻¹ * B₁ᵀ * P t)
      let K₂ : ℝ → Matrix (Fin d₂) (Fin d) ℝ :=
        fun t => (R₂eff t)⁻¹ * B₂ᵀ * P t
      let P_rhs : ℝ → Matrix (Fin d) (Fin d) ℝ :=
        fun t => Aᵀ * P t + P t * A + Q -
          P t * B₁ * R₁⁻¹ * B₁ᵀ * P t +
          P t * B₂ * (R₂eff t)⁻¹ * B₂ᵀ * P t +
          lam₂ t • (γ₂ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
      (∀ t ∈ Set.Ioo t₀ T, t ∉ F → -P' t = P_rhs t) →
      (∀ t ∈ Set.Icc t₀ T,
        (0 < d₂ → v₂ t ⬝ᵥ v₂ t = 1 ∧ Q₂eq t *ᵥ v₂ t = μ₂ t • v₂ t) ∧
        (d₂ = 0 → μ₂ t ≤ 0) ∧
        (μ₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t).PosSemidef) →
      (∀ t ∈ Set.Icc t₀ T,
        (γ₁ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) -
          P t * B₁ * R₁⁻¹ * R₁⁻¹ * B₁ᵀ * P t).PosSemidef ∧
        (γ₂ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) -
          P t * B₂ * (R₂eff t)⁻¹ * (R₂eff t)⁻¹ * B₂ᵀ * P t).PosSemidef) →
      (∀ t ∈ Set.Icc t₀ T, (P t).PosSemidef ∧ (Q₁eq t).PosDef) ∧
      (∀ t ∈ Set.Icc t₀ T, ∀ x : Fin d → ℝ,
        let H₁ : (Fin d₁ → ℝ) → Matrix (Fin d₁) (Fin d₁) ℝ → ℝ :=
          fun Γ₁ Sig₁ =>
            2 * (x ⬝ᵥ (P t *ᵥ (B₁ *ᵥ Γ₁))) + Γ₁ ⬝ᵥ (R₁ *ᵥ Γ₁) + (Q₁eq t * Sig₁).trace
        let Γ₁s : Fin d₁ → ℝ := K₁ t *ᵥ x
        Γ₁s ⬝ᵥ Γ₁s + (0 : Matrix (Fin d₁) (Fin d₁) ℝ).trace ≤ γ₁ ^ 2 * (x ⬝ᵥ x) ∧
        H₁ Γ₁s 0 = -(x ⬝ᵥ ((P t * B₁ * R₁⁻¹ * B₁ᵀ * P t) *ᵥ x)) ∧
        (∀ Γ₁ Sig₁, Sig₁.PosSemidef →
          H₁ Γ₁s 0 ≤ H₁ Γ₁ Sig₁ ∧ (H₁ Γ₁ Sig₁ = H₁ Γ₁s 0 → Γ₁ = Γ₁s ∧ Sig₁ = 0))) ∧
      (∀ t ∈ Set.Icc t₀ T, ∀ x : Fin d → ℝ,
        let H₂ : (Fin d₂ → ℝ) → Matrix (Fin d₂) (Fin d₂) ℝ → ℝ :=
          fun Γ₂ Sig₂ =>
            2 * (x ⬝ᵥ (P t *ᵥ (B₂ *ᵥ Γ₂))) - Γ₂ ⬝ᵥ (R₂ *ᵥ Γ₂) + (Q₂eq t * Sig₂).trace
        let Γ₂s : Fin d₂ → ℝ := K₂ t *ᵥ x
        let c : ℝ := γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂s ⬝ᵥ Γ₂s
        let Sig₂s : Matrix (Fin d₂) (Fin d₂) ℝ :=
          if 0 < μ₂ t then c • vecMulVec (v₂ t) (v₂ t) else 0
        0 ≤ c ∧ Sig₂s.PosSemidef ∧
        Γ₂s ⬝ᵥ Γ₂s + Sig₂s.trace ≤ γ₂ ^ 2 * (x ⬝ᵥ x) ∧
        H₂ Γ₂s Sig₂s =
          x ⬝ᵥ ((P t * B₂ * (R₂eff t)⁻¹ * B₂ᵀ * P t) *ᵥ x) +
            lam₂ t * γ₂ ^ 2 * (x ⬝ᵥ x) ∧
        (∀ Γ₂ Sig₂, Sig₂.PosSemidef → Γ₂ ⬝ᵥ Γ₂ + Sig₂.trace ≤ γ₂ ^ 2 * (x ⬝ᵥ x) →
          H₂ Γ₂ Sig₂ ≤ H₂ Γ₂s Sig₂s ∧
          (H₂ Γ₂ Sig₂ = H₂ Γ₂s Sig₂s →
            Γ₂ = Γ₂s ∧
            (0 < μ₂ t →
              Γ₂ ⬝ᵥ Γ₂ + Sig₂.trace = γ₂ ^ 2 * (x ⬝ᵥ x) ∧
              (μ₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t) * Sig₂ = 0) ∧
            (μ₂ t < 0 → Sig₂ = 0)))) ∧
      (∀ t ∈ Set.Icc t₀ T, ∀ x : Fin d → ℝ,
        let g : ℝ → ℝ := fun lam =>
          x ⬝ᵥ ((P t * B₂ * (R₂ + lam • (1 : Matrix (Fin d₂) (Fin d₂) ℝ))⁻¹ *
            B₂ᵀ * P t) *ᵥ x) + lam * γ₂ ^ 2 * (x ⬝ᵥ x)
        (∀ lam, lam₂ t ≤ lam →
          let Γlam : Fin d₂ → ℝ :=
            (R₂ + lam • (1 : Matrix (Fin d₂) (Fin d₂) ℝ))⁻¹ *ᵥ (B₂ᵀ *ᵥ (P t *ᵥ x))
          HasDerivAt g (γ₂ ^ 2 * (x ⬝ᵥ x) - Γlam ⬝ᵥ Γlam) lam) ∧
        (∀ l₁ l₂, lam₂ t ≤ l₁ → l₁ < l₂ →
          g l₁ ≤ g l₂ ∧ (x ≠ 0 → g l₁ < g l₂))) ∧
      ((∀ t ∈ Set.Ioo t₀ T, t ∉ F → ∀ x : Fin d → ℝ,
        let H₁ : (Fin d₁ → ℝ) → Matrix (Fin d₁) (Fin d₁) ℝ → ℝ :=
          fun Γ₁ Sig₁ =>
            2 * (x ⬝ᵥ (P t *ᵥ (B₁ *ᵥ Γ₁))) + Γ₁ ⬝ᵥ (R₁ *ᵥ Γ₁) + (Q₁eq t * Sig₁).trace
        let H₂ : (Fin d₂ → ℝ) → Matrix (Fin d₂) (Fin d₂) ℝ → ℝ :=
          fun Γ₂ Sig₂ =>
            2 * (x ⬝ᵥ (P t *ᵥ (B₂ *ᵥ Γ₂))) - Γ₂ ⬝ᵥ (R₂ *ᵥ Γ₂) + (Q₂eq t * Sig₂).trace
        let Γ₁s := K₁ t *ᵥ x
        let Γ₂s := K₂ t *ᵥ x
        let Sig₂s := if 0 < μ₂ t then
          (γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂s ⬝ᵥ Γ₂s) • vecMulVec (v₂ t) (v₂ t) else 0
        (-(x ⬝ᵥ (P' t *ᵥ x)) =
          x ⬝ᵥ (Q *ᵥ x) + 2 * (x ⬝ᵥ (P t *ᵥ (A *ᵥ x))) + H₁ Γ₁s 0 + H₂ Γ₂s Sig₂s) ∧
        (∀ Γ₁ Sig₁, Sig₁.PosSemidef → Γ₁ ⬝ᵥ Γ₁ + Sig₁.trace ≤ γ₁ ^ 2 * (x ⬝ᵥ x) →
          H₁ Γ₁s 0 + H₂ Γ₂s Sig₂s ≤ H₁ Γ₁ Sig₁ + H₂ Γ₂s Sig₂s) ∧
        (∀ Γ₂ Sig₂, Sig₂.PosSemidef → Γ₂ ⬝ᵥ Γ₂ + Sig₂.trace ≤ γ₂ ^ 2 * (x ⬝ᵥ x) →
          H₁ Γ₁s 0 + H₂ Γ₂ Sig₂ ≤ H₁ Γ₁s 0 + H₂ Γ₂s Sig₂s)) ∧
      (∀ t ∈ Set.Icc t₀ T, ∀ S : Matrix (Fin d) (Fin d) ℝ, S.PosSemidef →
        let M₁s := S * (K₁ t)ᵀ
        let W₁s := K₁ t * S * (K₁ t)ᵀ
        let M₂s := S * (K₂ t)ᵀ
        let W₂s := K₂ t * S * (K₂ t)ᵀ
        let Sig₂s := if 0 < μ₂ t then
          (γ₂ ^ 2 * S.trace - W₂s.trace) • vecMulVec (v₂ t) (v₂ t) else 0
        (fromBlocks S M₁s M₁sᵀ W₁s).PosSemidef ∧
        W₁s.trace + (0 : Matrix (Fin d₁) (Fin d₁) ℝ).trace ≤ γ₁ ^ 2 * S.trace ∧
        (fromBlocks S M₂s M₂sᵀ W₂s).PosSemidef ∧
        Sig₂s.PosSemidef ∧
        W₂s.trace + Sig₂s.trace ≤ γ₂ ^ 2 * S.trace) ∧
      (∀ (x₀ : Fin d → ℝ)
        (S : ℝ → Matrix (Fin d) (Fin d) ℝ)
        (M₁ : ℝ → Matrix (Fin d) (Fin d₁) ℝ)
        (W₁ Sig₁ : ℝ → Matrix (Fin d₁) (Fin d₁) ℝ)
        (M₂ : ℝ → Matrix (Fin d) (Fin d₂) ℝ)
        (W₂ Sig₂ : ℝ → Matrix (Fin d₂) (Fin d₂) ℝ),
        let S_rhs : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t =>
          A * S t + S t * Aᵀ +
          B₁ * (M₁ t)ᵀ + M₁ t * B₁ᵀ +
          B₂ * (M₂ t)ᵀ + M₂ t * B₂ᵀ +
          δ_π t • (B₁ * Sig₁ t * B₁ᵀ + B₂ * Sig₂ t * B₂ᵀ)
        let h_mom : ℝ → ℝ := fun t =>
          (Q * S t).trace + (R₁ * W₁ t).trace + (R₁ * Sig₁ t).trace -
          (R₂ * W₂ t).trace - (R₂ * Sig₂ t).trace
        let J_mom : ℝ := (Q_T * S T).trace + ∫ t in t₀..T, h_mom t
        S t₀ = vecMulVec x₀ x₀ →
        (∀ t ∈ Set.Icc t₀ T,
          (S t).PosSemidef ∧
          (fromBlocks (S t) (M₁ t) (M₁ t)ᵀ (W₁ t)).PosSemidef ∧
          (fromBlocks (S t) (M₂ t) (M₂ t)ᵀ (W₂ t)).PosSemidef ∧
          (Sig₁ t).PosSemidef ∧ (Sig₂ t).PosSemidef ∧
          (W₁ t).trace + (Sig₁ t).trace ≤ γ₁ ^ 2 * (S t).trace ∧
          (W₂ t).trace + (Sig₂ t).trace ≤ γ₂ ^ 2 * (S t).trace) →
        (∀ i j, ContinuousOn (fun t => S t i j) (Set.Icc t₀ T)) →
        (∀ t ∈ Set.Ioo t₀ T, t ∉ F →
          ∀ i j, HasDerivAt (fun s => S s i j) (S_rhs t i j) t) →
        IntervalIntegrable h_mom MeasureTheory.volume t₀ T →
        IntervalIntegrable (fun t => (P' t * S t + P t * S_rhs t).trace)
          MeasureTheory.volume t₀ T →
        let opt₁ := ∀ t ∈ Set.Ioo t₀ T, t ∉ F →
          M₁ t = S t * (K₁ t)ᵀ ∧ W₁ t = K₁ t * S t * (K₁ t)ᵀ ∧ Sig₁ t = 0
        let opt₂ := ∀ t ∈ Set.Ioo t₀ T, t ∉ F →
          M₂ t = S t * (K₂ t)ᵀ ∧ W₂ t = K₂ t * S t * (K₂ t)ᵀ ∧
          Sig₂ t = if 0 < μ₂ t then
            (γ₂ ^ 2 * (S t).trace - (W₂ t).trace) • vecMulVec (v₂ t) (v₂ t) else 0
        (opt₁ → J_mom ≤ x₀ ⬝ᵥ (P t₀ *ᵥ x₀)) ∧
        (opt₂ → x₀ ⬝ᵥ (P t₀ *ᵥ x₀) ≤ J_mom) ∧
        (opt₁ → opt₂ → J_mom = x₀ ⬝ᵥ (P t₀ *ᵥ x₀)))) ∧
      (∀ t ∈ Set.Icc t₀ T, δ_π t = 0 →
        Q₂eq t = -R₂ ∧ lam₂ t = 0 ∧
        (∀ x : Fin d → ℝ,
          (if 0 < μ₂ t then
            (γ₂ ^ 2 * (x ⬝ᵥ x) - (K₂ t *ᵥ x) ⬝ᵥ (K₂ t *ᵥ x)) •
              vecMulVec (v₂ t) (v₂ t)
          else 0) = 0) ∧
        P_rhs t = Aᵀ * P t + P t * A + Q -
          P t * B₁ * R₁⁻¹ * B₁ᵀ * P t +
          P t * B₂ * R₂⁻¹ * B₂ᵀ * P t) := by
  intro d d₁ d₂ A B₁ B₂ Q Q_T R₁ R₂ γ₁ γ₂ t₀ T δ_π P P' μ₂ v₂ F
    hQ hQT hR₁ hR₂ hγ₁ hγ₂ ht hδ hPsym hPcont hPderiv hPT
    Q₁eq Q₂eq lam₂ R₂eff K₁ K₂ P_rhs hGRDE hspec hcap
  have hK₁_sq : ∀ t ∈ Icc t₀ T, (K₁ t)ᵀ * K₁ t = P t * B₁ * R₁⁻¹ * R₁⁻¹ * B₁ᵀ * P t := by
    intro t ht'
    simp [K₁, Matrix.transpose_mul, herm_tr (hPsym t ht'), herm_tr (posDef_inv_isHerm hR₁),
      Matrix.mul_assoc]
  have hK₂_sq : ∀ t ∈ Icc t₀ T,
      (K₂ t)ᵀ * K₂ t = P t * B₂ * (R₂eff t)⁻¹ * (R₂eff t)⁻¹ * B₂ᵀ * P t := by
    intro t ht'
    have hReff : (R₂eff t).PosDef := posDef_smul_one_add hR₂ (le_max_left 0 (μ₂ t))
    simp [K₂, Matrix.transpose_mul, herm_tr (hPsym t ht'), herm_tr (posDef_inv_isHerm hReff),
      Matrix.mul_assoc]
  have hnorm_K₁ : ∀ t ∈ Icc t₀ T, ∀ x : Fin d → ℝ,
      (K₁ t *ᵥ x) ⬝ᵥ (K₁ t *ᵥ x) ≤ γ₁ ^ 2 * (x ⬝ᵥ x) := by
    intro t ht' x
    have h1 : 0 ≤ x ⬝ᵥ ((γ₁ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) -
        P t * B₁ * R₁⁻¹ * R₁⁻¹ * B₁ᵀ * P t) *ᵥ x) := by
      simpa using (hcap t ht').1.dotProduct_mulVec_nonneg x
    rw [← hK₁_sq t ht', Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at h1
    have h2 : x ⬝ᵥ (((K₁ t)ᵀ * K₁ t) *ᵥ x) = (K₁ t *ᵥ x) ⬝ᵥ (K₁ t *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    linarith
  have hnorm_K₂ : ∀ t ∈ Icc t₀ T, ∀ x : Fin d → ℝ,
      (K₂ t *ᵥ x) ⬝ᵥ (K₂ t *ᵥ x) ≤ γ₂ ^ 2 * (x ⬝ᵥ x) := by
    intro t ht' x
    have h1 : 0 ≤ x ⬝ᵥ ((γ₂ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) -
        P t * B₂ * (R₂eff t)⁻¹ * (R₂eff t)⁻¹ * B₂ᵀ * P t) *ᵥ x) := by
      simpa using (hcap t ht').2.dotProduct_mulVec_nonneg x
    rw [← hK₂_sq t ht', Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at h1
    have h2 : x ⬝ᵥ (((K₂ t)ᵀ * K₂ t) *ᵥ x) = (K₂ t *ᵥ x) ⬝ᵥ (K₂ t *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    linarith
  -- Part (2): P(t) ⪰ 0 and Q₁eq(t) ≻ 0
  have hP_psd : ∀ t ∈ Icc t₀ T, (P t).PosSemidef :=
    riccati_psd A B₁ B₂ Q Q_T R₁ R₂ γ₂ t₀ T P P' lam₂ F
      hQ hQT hR₁ hR₂ (fun s => le_max_left 0 (μ₂ s)) hPsym hPcont hPderiv hPT hGRDE
  have hQ₁_pd : ∀ t ∈ Icc t₀ T, (Q₁eq t).PosDef := by
    intro t ht'
    change (δ_π t • (B₁ᵀ * P t * B₁) + R₁).PosDef
    rw [add_comm]
    apply posDef_add_psd hR₁
    exact (by simpa [conjTranspose_eq_transpose_of_trivial] using
      (hP_psd t ht').conjTranspose_mul_mul_same B₁ : (B₁ᵀ * P t * B₁).PosSemidef).smul (hδ t ht')
  -- Part (2)
  refine ⟨fun t ht' => ⟨hP_psd t ht', hQ₁_pd t ht'⟩, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  -- Part (3): Player 1 optimality
  · intro t ht' x
    dsimp only
    refine ⟨by simpa using hnorm_K₁ t ht' x, ?_, ?_⟩
    · have hsq := h1_complete_square (hPsym t ht') hR₁ x (K₁ t *ᵥ x) (0 : Matrix (Fin d₁) (Fin d₁) ℝ)
        (B₁ := B₁) (Q₁eq := Q₁eq t)
      have hΓeq : K₁ t *ᵥ x = -(R₁⁻¹ * B₁ᵀ * P t) *ᵥ x := rfl
      rw [hsq, ← hΓeq]; simp
    · intro Γ₁ Sig₁ hSig₁
      have hsq := h1_complete_square (hPsym t ht') hR₁ x Γ₁ Sig₁ (B₁ := B₁) (Q₁eq := Q₁eq t)
      have hsq0 := h1_complete_square (hPsym t ht') hR₁ x (K₁ t *ᵥ x) 0 (B₁ := B₁) (Q₁eq := Q₁eq t)
      have hΓnn : 0 ≤ (Γ₁ - K₁ t *ᵥ x) ⬝ᵥ (R₁ *ᵥ (Γ₁ - K₁ t *ᵥ x)) := by
        simpa using hR₁.posSemidef.dotProduct_mulVec_nonneg (Γ₁ - K₁ t *ᵥ x)
      have hSnn : 0 ≤ (Q₁eq t * Sig₁).trace := psd_trace_mul_nonneg (hQ₁_pd t ht').posSemidef hSig₁
      have hΓeq : K₁ t *ᵥ x = -(R₁⁻¹ * B₁ᵀ * P t) *ᵥ x := rfl
      have hval0 : 2 * (x ⬝ᵥ (P t *ᵥ (B₁ *ᵥ (K₁ t *ᵥ x)))) +
          (K₁ t *ᵥ x) ⬝ᵥ (R₁ *ᵥ (K₁ t *ᵥ x)) + (Q₁eq t * 0).trace =
          -(x ⬝ᵥ ((P t * B₁ * R₁⁻¹ * B₁ᵀ * P t) *ᵥ x)) := by
        rw [hsq0, ← hΓeq]; simp
      have hval : 2 * (x ⬝ᵥ (P t *ᵥ (B₁ *ᵥ Γ₁))) + Γ₁ ⬝ᵥ (R₁ *ᵥ Γ₁) + (Q₁eq t * Sig₁).trace =
          -(x ⬝ᵥ ((P t * B₁ * R₁⁻¹ * B₁ᵀ * P t) *ᵥ x)) +
          (Γ₁ - K₁ t *ᵥ x) ⬝ᵥ (R₁ *ᵥ (Γ₁ - K₁ t *ᵥ x)) + (Q₁eq t * Sig₁).trace := by
        rw [hsq, ← hΓeq]
      refine ⟨by linarith, fun heq => ?_⟩
      have hΓ0 : (Γ₁ - K₁ t *ᵥ x) ⬝ᵥ (R₁ *ᵥ (Γ₁ - K₁ t *ᵥ x)) = 0 := by linarith
      have hS0 : (Q₁eq t * Sig₁).trace = 0 := by linarith
      constructor
      · by_contra hne
        have hpos : 0 < (Γ₁ - K₁ t *ᵥ x) ⬝ᵥ (R₁ *ᵥ (Γ₁ - K₁ t *ᵥ x)) := by
          simpa using hR₁.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
        linarith
      · exact posDef_eq_zero_of_trace_eq_zero (hQ₁_pd t ht') hSig₁ hS0
  -- Part (4): Player 2 optimality
  · intro t ht' x
    dsimp only
    set Γ₂s := K₂ t *ᵥ x
    set c := γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂s ⬝ᵥ Γ₂s
    set Sig₂s : Matrix (Fin d₂) (Fin d₂) ℝ :=
      if 0 < μ₂ t then c • vecMulVec (v₂ t) (v₂ t) else 0
    have hc : 0 ≤ c := sub_nonneg.mpr (hnorm_K₂ t ht' x)
    have hlam_nn : 0 ≤ lam₂ t := le_max_left 0 (μ₂ t)
    have hReff : (R₂eff t).PosDef := posDef_smul_one_add hR₂ hlam_nn
    have hSig₂s_psd : Sig₂s.PosSemidef := by
      dsimp only [Sig₂s]
      split_ifs
      · exact (psd_vecMulVec (v₂ t)).smul hc
      · exact Matrix.PosSemidef.zero
    have hSig₂s_tr : Sig₂s.trace ≤ c := by
      dsimp only [Sig₂s]
      split_ifs with hμ
      · have hd2 : 0 < d₂ := by
          by_contra hd0; push Not at hd0
          have := (hspec t ht').2.1 (Nat.eq_zero_of_le_zero hd0); linarith
        rw [Matrix.trace_smul, Matrix.trace_vecMulVec, ((hspec t ht').1 hd2).1, smul_eq_mul, mul_one]
      · simpa using hc
    have hcap₂s : Γ₂s ⬝ᵥ Γ₂s + Sig₂s.trace ≤ γ₂ ^ 2 * (x ⬝ᵥ x) := by linarith
    have hopt_val : 2 * (x ⬝ᵥ (P t *ᵥ (B₂ *ᵥ Γ₂s))) - Γ₂s ⬝ᵥ (R₂ *ᵥ Γ₂s) +
        (Q₂eq t * Sig₂s).trace =
        x ⬝ᵥ ((P t * B₂ * (R₂eff t)⁻¹ * B₂ᵀ * P t) *ᵥ x) + lam₂ t * γ₂ ^ 2 * (x ⬝ᵥ x) := by
      have hsq := h2_complete_square (hPsym t ht') hR₂ hlam_nn x Γ₂s Sig₂s
        (B₂ := B₂) (Q₂eq := Q₂eq t) (γ₂ := γ₂)
      have hsq' : 2 * (x ⬝ᵥ (P t *ᵥ (B₂ *ᵥ Γ₂s))) - Γ₂s ⬝ᵥ (R₂ *ᵥ Γ₂s) +
          (Q₂eq t * Sig₂s).trace + lam₂ t * (γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂s ⬝ᵥ Γ₂s - Sig₂s.trace) =
          x ⬝ᵥ ((P t * B₂ * (R₂eff t)⁻¹ * B₂ᵀ * P t) *ᵥ x) + lam₂ t * γ₂ ^ 2 * (x ⬝ᵥ x) +
          ((Q₂eq t - lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)) * Sig₂s).trace := by
        simpa [R₂eff, K₂, Γ₂s, sub_self, mulVec_zero, dotProduct_zero] using hsq
      have hslack1 : lam₂ t * (γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂s ⬝ᵥ Γ₂s - Sig₂s.trace) = 0 := by
        dsimp only [Sig₂s, lam₂]
        split_ifs with hμ
        · have hd2 : 0 < d₂ := by
            by_contra hd0; push Not at hd0
            have := (hspec t ht').2.1 (Nat.eq_zero_of_le_zero hd0); linarith
          rw [Matrix.trace_smul, Matrix.trace_vecMulVec, ((hspec t ht').1 hd2).1,
            smul_eq_mul, mul_one]
          simp [c]
        · rw [max_eq_left (le_of_not_gt hμ), zero_mul]
      have hslack2 : ((Q₂eq t - lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)) * Sig₂s).trace = 0 := by
        dsimp only [Sig₂s, lam₂]
        split_ifs with hμ
        · have hd2 : 0 < d₂ := by
            by_contra hd0; push Not at hd0
            have := (hspec t ht').2.1 (Nat.eq_zero_of_le_zero hd0); linarith
          rw [max_eq_right hμ.le, Matrix.mul_smul, Matrix.trace_smul, tr_vecMulVec_mul,
            Matrix.sub_mulVec, ((hspec t ht').1 hd2).2, Matrix.smul_mulVec, Matrix.one_mulVec,
            sub_self, dotProduct_zero, smul_eq_mul, mul_zero]
        · simp
      linarith
    refine ⟨hc, hSig₂s_psd, hcap₂s, hopt_val, ?_⟩
    intro Γ₂ Sig₂ hSig₂ hcap₂
    have hsq := h2_complete_square (hPsym t ht') hR₂ hlam_nn x Γ₂ Sig₂
      (B₂ := B₂) (Q₂eq := Q₂eq t) (γ₂ := γ₂)
    have hsq' : 2 * (x ⬝ᵥ (P t *ᵥ (B₂ *ᵥ Γ₂))) - Γ₂ ⬝ᵥ (R₂ *ᵥ Γ₂) +
        (Q₂eq t * Sig₂).trace + lam₂ t * (γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂ ⬝ᵥ Γ₂ - Sig₂.trace) =
        x ⬝ᵥ ((P t * B₂ * (R₂eff t)⁻¹ * B₂ᵀ * P t) *ᵥ x) + lam₂ t * γ₂ ^ 2 * (x ⬝ᵥ x) -
        (Γ₂ - Γ₂s) ⬝ᵥ (R₂eff t *ᵥ (Γ₂ - Γ₂s)) -
        ((lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t) * Sig₂).trace := by
      have hneg : ((Q₂eq t - lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)) * Sig₂).trace =
          -((lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t) * Sig₂).trace := by
        rw [← Matrix.trace_neg, ← Matrix.neg_mul, neg_sub]
      rw [hneg] at hsq
      simpa [R₂eff, K₂, Γ₂s, sub_eq_add_neg, add_assoc] using hsq
    have hup_lam : (lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t).PosSemidef := by
      have heq : lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t =
          (lam₂ t - μ₂ t) • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) +
          (μ₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t) := by
        rw [sub_smul]; abel
      rw [heq]
      exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (le_max_right 0 (μ₂ t)))).add
        (hspec t ht').2.2
    have ht1 : 0 ≤ lam₂ t * (γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂ ⬝ᵥ Γ₂ - Sig₂.trace) :=
      mul_nonneg hlam_nn (by linarith)
    have ht2 : 0 ≤ (Γ₂ - Γ₂s) ⬝ᵥ (R₂eff t *ᵥ (Γ₂ - Γ₂s)) := by
      simpa using hReff.posSemidef.dotProduct_mulVec_nonneg (Γ₂ - Γ₂s)
    have ht3 : 0 ≤ ((lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t) * Sig₂).trace :=
      psd_trace_mul_nonneg hup_lam hSig₂
    refine ⟨by linarith, fun heq => ?_⟩
    have h1z : lam₂ t * (γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂ ⬝ᵥ Γ₂ - Sig₂.trace) = 0 := by linarith
    have h2z : (Γ₂ - Γ₂s) ⬝ᵥ (R₂eff t *ᵥ (Γ₂ - Γ₂s)) = 0 := by linarith
    have h3z : ((lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t) * Sig₂).trace = 0 := by
      linarith
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne
      have hpos : 0 < (Γ₂ - Γ₂s) ⬝ᵥ (R₂eff t *ᵥ (Γ₂ - Γ₂s)) := by
        simpa using hReff.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
      linarith
    · intro hμ
      have hlam_eq : lam₂ t = μ₂ t := max_eq_right hμ.le
      rw [hlam_eq] at h1z h3z
      exact ⟨by have := (mul_eq_zero.mp h1z).resolve_left hμ.ne'; linarith,
        psd_mul_eq_zero_of_trace_eq_zero (hspec t ht').2.2 hSig₂ h3z⟩
    · intro hμ
      have hlam_eq : lam₂ t = 0 := max_eq_left hμ.le
      rw [hlam_eq, zero_smul, zero_sub] at h3z
      have hnegQ : (-Q₂eq t).PosDef := by
        have heq : -Q₂eq t = (-μ₂ t) • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) +
            (μ₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t) := by
          ext i j; simp [sub_eq_add_neg, add_assoc]
        rw [heq]
        apply posDef_add_psd _ (hspec t ht').2.2
        exact Matrix.PosDef.one.smul (by linarith)
      exact posDef_eq_zero_of_trace_eq_zero hnegQ hSig₂ h3z
  -- Part (5): Dual derivative and strict monotonicity
  · intro t ht' x
    obtain ⟨U, rho, hU1, hU2, hrho, hRspec⟩ := posDef_spectral_form hR₂
    let w : Fin d₂ → ℝ := B₂ᵀ *ᵥ (P t *ᵥ x)
    let a : Fin d₂ → ℝ := Uᵀ *ᵥ w
    have hg_eq : ∀ lam, (∀ i, rho i + lam ≠ 0) →
        x ⬝ᵥ ((P t * B₂ * (R₂ + lam • (1 : Matrix (Fin d₂) (Fin d₂) ℝ))⁻¹ *
          B₂ᵀ * P t) *ᵥ x) + lam * γ₂ ^ 2 * (x ⬝ᵥ x) =
        (∑ i : Fin d₂, a i ^ 2 * (rho i + lam)⁻¹) + lam * γ₂ ^ 2 * (x ⬝ᵥ x) := by
      intro lam hne
      congr 1
      rw [inv_add_smul_spectral hU1 hU2 hRspec hne]
      have h1 : x ⬝ᵥ ((P t * B₂ * (U * Matrix.diagonal (fun i => (rho i + lam)⁻¹) * Uᵀ) *
          B₂ᵀ * P t) *ᵥ x) =
          w ⬝ᵥ ((U * Matrix.diagonal (fun i => (rho i + lam)⁻¹) * Uᵀ) *ᵥ w) := by
        set M := U * Matrix.diagonal (fun i => (rho i + lam)⁻¹) * Uᵀ
        calc x ⬝ᵥ ((P t * B₂ * M * B₂ᵀ * P t) *ᵥ x)
            = x ⬝ᵥ (P t *ᵥ (B₂ *ᵥ (M *ᵥ w))) := by simp [w, mulVec_mulVec, Matrix.mul_assoc]
          _ = (P t *ᵥ x) ⬝ᵥ (B₂ *ᵥ (M *ᵥ w)) := by
              rw [dot_mulVec_sym (hPsym t ht'), dotProduct_comm]
          _ = (B₂ᵀ *ᵥ (P t *ᵥ x)) ⬝ᵥ (M *ᵥ w) := by
              rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
          _ = w ⬝ᵥ (M *ᵥ w) := rfl
      rw [h1, show (U * Matrix.diagonal (fun i => (rho i + lam)⁻¹) * Uᵀ) *ᵥ w =
          U *ᵥ (Matrix.diagonal (fun i => (rho i + lam)⁻¹) *ᵥ a) by
        simp [a, mulVec_mulVec, Matrix.mul_assoc]]
      rw [dotProduct_mulVec, ← mulVec_transpose]
      simp [a, dotProduct, mulVec_diagonal, sq, mul_left_comm, mul_comm]
    have hnorm_eq : ∀ lam, (∀ i, rho i + lam ≠ 0) →
        ((R₂ + lam • (1 : Matrix (Fin d₂) (Fin d₂) ℝ))⁻¹ *ᵥ w) ⬝ᵥ
          ((R₂ + lam • (1 : Matrix (Fin d₂) (Fin d₂) ℝ))⁻¹ *ᵥ w) =
        ∑ i : Fin d₂, a i ^ 2 * ((rho i + lam)⁻¹) ^ 2 := by
      intro lam hne
      rw [inv_add_smul_spectral hU1 hU2 hRspec hne]
      set d_vec := Matrix.diagonal (fun i => (rho i + lam)⁻¹) *ᵥ a
      have hv : (U * Matrix.diagonal (fun i => (rho i + lam)⁻¹) * Uᵀ) *ᵥ w = U *ᵥ d_vec := by
        simp [d_vec, a, mulVec_mulVec, Matrix.mul_assoc]
      rw [hv, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU1, Matrix.one_mulVec]
      simp [d_vec, dotProduct, mulVec_diagonal, sq, mul_left_comm, mul_comm, mul_assoc]
    have hcap_at : ∀ lam, lam₂ t ≤ lam →
        ∑ i : Fin d₂, a i ^ 2 * ((rho i + lam)⁻¹) ^ 2 ≤ γ₂ ^ 2 * (x ⬝ᵥ x) := by
      intro lam hlam
      have hlam_nn : 0 ≤ lam := le_trans (le_max_left 0 (μ₂ t)) hlam
      have hlam2_nn : 0 ≤ lam₂ t := le_max_left 0 (μ₂ t)
      have hne1 : ∀ i, rho i + lam ≠ 0 := fun i => (by linarith [hrho i] : 0 < rho i + lam).ne'
      have hne2 : ∀ i, rho i + lam₂ t ≠ 0 := fun i => (by linarith [hrho i] : 0 < rho i + lam₂ t).ne'
      have hle : ∑ i : Fin d₂, a i ^ 2 * ((rho i + lam)⁻¹) ^ 2 ≤
          ∑ i : Fin d₂, a i ^ 2 * ((rho i + lam₂ t)⁻¹) ^ 2 := by
        apply Finset.sum_le_sum; intro i _
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hrho i]))
        exact inv_anti₀ (by linarith [hrho i]) (by linarith)
      rw [← hnorm_eq (lam₂ t) hne2] at hle
      have hK := hnorm_K₂ t ht' x
      have hKeq : K₂ t *ᵥ x = (R₂ + lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ))⁻¹ *ᵥ w := by
        simp [K₂, R₂eff, w, mulVec_mulVec, Matrix.mul_assoc]
      rw [hKeq] at hK
      exact le_trans hle hK
    dsimp only
    refine ⟨?_, ?_⟩
    · intro lam hlam
      have hlam_nn : 0 ≤ lam := le_trans (le_max_left 0 (μ₂ t)) hlam
      have hne_ev : ∀ᶠ r in nhds lam, ∀ i, rho i + r ≠ 0 := by
        rw [Filter.eventually_all]
        intro i
        have hpos : 0 < rho i + lam := by linarith [hrho i]
        exact Filter.eventually_of_mem ((continuous_const.add continuous_id).continuousAt.eventually
          (lt_mem_nhds hpos)) fun r hr => hr.ne'
      have hev : (fun r => x ⬝ᵥ ((P t * B₂ * (R₂ + r • (1 : Matrix (Fin d₂) (Fin d₂) ℝ))⁻¹ *
            B₂ᵀ * P t) *ᵥ x) + r * γ₂ ^ 2 * (x ⬝ᵥ x)) =ᶠ[nhds lam]
          (fun r => (∑ i : Fin d₂, a i ^ 2 * (rho i + r)⁻¹) + r * γ₂ ^ 2 * (x ⬝ᵥ x)) :=
        Filter.eventually_of_mem hne_ev fun r hr => hg_eq r hr
      have hne_lam : ∀ i, rho i + lam ≠ 0 := fun i => (by linarith [hrho i] : 0 < rho i + lam).ne'
      have hd1 : HasDerivAt (fun r => ∑ i : Fin d₂, a i ^ 2 * (rho i + r)⁻¹)
          (∑ i : Fin d₂, -(a i ^ 2 * ((rho i + lam)⁻¹) ^ 2)) lam := by
        apply HasDerivAt.fun_sum; intro i _
        have hadd : HasDerivAt (fun r => rho i + r) 1 lam := (hasDerivAt_id lam).const_add (rho i)
        have hinv := hadd.inv (hne_lam i)
        exact (hinv.const_mul (a i ^ 2)).congr_deriv (by rw [inv_pow]; ring)
      have hd2 : HasDerivAt (fun r => r * γ₂ ^ 2 * (x ⬝ᵥ x)) (γ₂ ^ 2 * (x ⬝ᵥ x)) lam := by
        simpa [mul_assoc] using (hasDerivAt_id lam).mul_const (γ₂ ^ 2 * (x ⬝ᵥ x))
      have hsum := hd1.add hd2
      rw [hnorm_eq lam hne_lam]
      have heq_d : (∑ i : Fin d₂, -(a i ^ 2 * ((rho i + lam)⁻¹) ^ 2)) + γ₂ ^ 2 * (x ⬝ᵥ x) =
          γ₂ ^ 2 * (x ⬝ᵥ x) - ∑ i : Fin d₂, a i ^ 2 * ((rho i + lam)⁻¹) ^ 2 := by
        rw [Finset.sum_neg_distrib]; ring
      rw [heq_d] at hsum
      exact hsum.congr_of_eventuallyEq hev
    · intro l₁ l₂ hl₁ hlt
      have hl₁_nn : 0 ≤ l₁ := le_trans (le_max_left 0 (μ₂ t)) hl₁
      have hl₂_nn : 0 ≤ l₂ := le_trans hl₁_nn hlt.le
      have hne1 : ∀ i, rho i + l₁ ≠ 0 := fun i => (by linarith [hrho i] : 0 < rho i + l₁).ne'
      have hne2 : ∀ i, rho i + l₂ ≠ 0 := fun i => (by linarith [hrho i] : 0 < rho i + l₂).ne'
      rw [hg_eq l₁ hne1, hg_eq l₂ hne2]
      have hdiff : ((∑ i : Fin d₂, a i ^ 2 * (rho i + l₂)⁻¹) + l₂ * γ₂ ^ 2 * (x ⬝ᵥ x)) -
          ((∑ i : Fin d₂, a i ^ 2 * (rho i + l₁)⁻¹) + l₁ * γ₂ ^ 2 * (x ⬝ᵥ x)) =
          (l₂ - l₁) * (γ₂ ^ 2 * (x ⬝ᵥ x) -
            ∑ i : Fin d₂, a i ^ 2 * ((rho i + l₁)⁻¹ * (rho i + l₂)⁻¹)) := by
        have hsum : (∑ i : Fin d₂, a i ^ 2 * (rho i + l₁)⁻¹) -
            (∑ i : Fin d₂, a i ^ 2 * (rho i + l₂)⁻¹) =
            (l₂ - l₁) * ∑ i : Fin d₂, a i ^ 2 * ((rho i + l₁)⁻¹ * (rho i + l₂)⁻¹) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          field_simp [hne1 i, hne2 i]; ring
        linarith
      have hterm_le : ∀ i : Fin d₂,
          a i ^ 2 * ((rho i + l₁)⁻¹ * (rho i + l₂)⁻¹) ≤ a i ^ 2 * ((rho i + l₁)⁻¹) ^ 2 := by
        intro i
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [sq]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by linarith [hrho i]))
        exact inv_anti₀ (by linarith [hrho i]) (by linarith)
      have hsum_le : ∑ i : Fin d₂, a i ^ 2 * ((rho i + l₁)⁻¹ * (rho i + l₂)⁻¹) ≤
          γ₂ ^ 2 * (x ⬝ᵥ x) :=
        le_trans (Finset.sum_le_sum fun i _ => hterm_le i) (hcap_at l₁ hl₁)
      refine ⟨by nlinarith, fun hx => ?_⟩
      have hstrict : ∑ i : Fin d₂, a i ^ 2 * ((rho i + l₁)⁻¹ * (rho i + l₂)⁻¹) <
          γ₂ ^ 2 * (x ⬝ᵥ x) := by
        by_cases ha : ∃ i, a i ≠ 0
        · obtain ⟨i₀, hi₀⟩ := ha
          have hlt_i : a i₀ ^ 2 * ((rho i₀ + l₁)⁻¹ * (rho i₀ + l₂)⁻¹) <
              a i₀ ^ 2 * ((rho i₀ + l₁)⁻¹) ^ 2 := by
            apply mul_lt_mul_of_pos_left _ (sq_pos_of_ne_zero hi₀)
            rw [sq]
            apply mul_lt_mul_of_pos_left _ (inv_pos.mpr (by linarith [hrho i₀]))
            exact inv_strictAnti₀ (by linarith [hrho i₀]) (by linarith)
          exact lt_of_lt_of_le
            (Finset.sum_lt_sum (fun i _ => hterm_le i) ⟨i₀, Finset.mem_univ i₀, hlt_i⟩)
            (hcap_at l₁ hl₁)
        · push Not at ha
          have hzero : ∑ i : Fin d₂, a i ^ 2 * ((rho i + l₁)⁻¹ * (rho i + l₂)⁻¹) = 0 := by
            simp [ha]
          rw [hzero]
          have hxpos : 0 < x ⬝ᵥ x := by
            by_contra hle; push Not at hle
            exact hx (dotProduct_self_eq_zero.mp (le_antisymm hle (dotProduct_self_star_nonneg x)))
          exact mul_pos (sq_pos_of_pos hγ₂) hxpos
      nlinarith
  -- Part (6a): Pointwise HJI PDE and local saddle point
  · intro t ht' hsF x
    dsimp only
    have hsIcc : t ∈ Icc t₀ T := Ioo_subset_Icc_self ht'
    have hlam_nn : 0 ≤ lam₂ t := le_max_left 0 (μ₂ t)
    set Γ₁s := K₁ t *ᵥ x
    set Γ₂s := K₂ t *ᵥ x
    set c := γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂s ⬝ᵥ Γ₂s
    set Sig₂s : Matrix (Fin d₂) (Fin d₂) ℝ :=
      if 0 < μ₂ t then c • vecMulVec (v₂ t) (v₂ t) else 0
    have h1val : 2 * (x ⬝ᵥ (P t *ᵥ (B₁ *ᵥ Γ₁s))) + Γ₁s ⬝ᵥ (R₁ *ᵥ Γ₁s) +
        (Q₁eq t * (0 : Matrix (Fin d₁) (Fin d₁) ℝ)).trace =
        -(x ⬝ᵥ ((P t * B₁ * R₁⁻¹ * B₁ᵀ * P t) *ᵥ x)) := by
      have hsq := h1_complete_square (hPsym t hsIcc) hR₁ x Γ₁s 0 (B₁ := B₁) (Q₁eq := Q₁eq t)
      have hΓeq : Γ₁s = -(R₁⁻¹ * B₁ᵀ * P t) *ᵥ x := rfl
      rw [hsq, ← hΓeq]; simp
    have h2val : 2 * (x ⬝ᵥ (P t *ᵥ (B₂ *ᵥ Γ₂s))) - Γ₂s ⬝ᵥ (R₂ *ᵥ Γ₂s) +
        (Q₂eq t * Sig₂s).trace =
        x ⬝ᵥ ((P t * B₂ * (R₂eff t)⁻¹ * B₂ᵀ * P t) *ᵥ x) + lam₂ t * γ₂ ^ 2 * (x ⬝ᵥ x) := by
      have hsq := h2_complete_square (hPsym t hsIcc) hR₂ hlam_nn x Γ₂s Sig₂s
        (B₂ := B₂) (Q₂eq := Q₂eq t) (γ₂ := γ₂)
      have hslack1 : lam₂ t * (γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂s ⬝ᵥ Γ₂s - Sig₂s.trace) = 0 := by
        dsimp only [Sig₂s, lam₂]
        split_ifs with hμ
        · have hd2 : 0 < d₂ := by
            by_contra hd0; push Not at hd0
            have := (hspec t hsIcc).2.1 (Nat.eq_zero_of_le_zero hd0); linarith
          rw [Matrix.trace_smul, Matrix.trace_vecMulVec, ((hspec t hsIcc).1 hd2).1,
            smul_eq_mul, mul_one]; simp [c]
        · rw [max_eq_left (le_of_not_gt hμ), zero_mul]
      have hslack2 : ((Q₂eq t - lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)) * Sig₂s).trace = 0 := by
        dsimp only [Sig₂s, lam₂]
        split_ifs with hμ
        · have hd2 : 0 < d₂ := by
            by_contra hd0; push Not at hd0
            have := (hspec t hsIcc).2.1 (Nat.eq_zero_of_le_zero hd0); linarith
          rw [max_eq_right hμ.le, Matrix.mul_smul, Matrix.trace_smul, tr_vecMulVec_mul,
            Matrix.sub_mulVec, ((hspec t hsIcc).1 hd2).2, Matrix.smul_mulVec, Matrix.one_mulVec,
            sub_self, dotProduct_zero, smul_eq_mul, mul_zero]
        · simp
      have hsq' : 2 * (x ⬝ᵥ (P t *ᵥ (B₂ *ᵥ Γ₂s))) - Γ₂s ⬝ᵥ (R₂ *ᵥ Γ₂s) +
          (Q₂eq t * Sig₂s).trace + lam₂ t * (γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂s ⬝ᵥ Γ₂s - Sig₂s.trace) =
          x ⬝ᵥ ((P t * B₂ * (R₂eff t)⁻¹ * B₂ᵀ * P t) *ᵥ x) + lam₂ t * γ₂ ^ 2 * (x ⬝ᵥ x) +
          ((Q₂eq t - lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)) * Sig₂s).trace := by
        simpa [R₂eff, K₂, Γ₂s, sub_self, mulVec_zero, dotProduct_zero] using hsq
      linarith
    refine ⟨?_, ?_, ?_⟩
    · have hG : -(x ⬝ᵥ (P' t *ᵥ x)) = x ⬝ᵥ (P_rhs t *ᵥ x) := by
        rw [← dotProduct_neg, ← Matrix.neg_mulVec, hGRDE t ht' hsF]
      rw [hG, h1val, h2val]
      dsimp only [P_rhs]
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
      have hA : x ⬝ᵥ ((Aᵀ * P t) *ᵥ x) = x ⬝ᵥ (P t *ᵥ (A *ᵥ x)) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
          dotProduct_comm (A *ᵥ x), dot_mulVec_sym (hPsym t hsIcc), dotProduct_comm]
      have hA' : x ⬝ᵥ ((P t * A) *ᵥ x) = x ⬝ᵥ (P t *ᵥ (A *ᵥ x)) := by
        rw [← mulVec_mulVec]
      rw [hA, hA']; ring
    · intro Γ₁ Sig₁ hSig₁ _
      have hsq := h1_complete_square (hPsym t hsIcc) hR₁ x Γ₁ Sig₁ (B₁ := B₁) (Q₁eq := Q₁eq t)
      have hΓnn : 0 ≤ (Γ₁ - Γ₁s) ⬝ᵥ (R₁ *ᵥ (Γ₁ - Γ₁s)) := by
        simpa using hR₁.posSemidef.dotProduct_mulVec_nonneg (Γ₁ - Γ₁s)
      have hSnn : 0 ≤ (Q₁eq t * Sig₁).trace := psd_trace_mul_nonneg (hQ₁_pd t hsIcc).posSemidef hSig₁
      have : 2 * (x ⬝ᵥ (P t *ᵥ (B₁ *ᵥ Γ₁))) + Γ₁ ⬝ᵥ (R₁ *ᵥ Γ₁) + (Q₁eq t * Sig₁).trace =
          -(x ⬝ᵥ ((P t * B₁ * R₁⁻¹ * B₁ᵀ * P t) *ᵥ x)) +
          (Γ₁ - Γ₁s) ⬝ᵥ (R₁ *ᵥ (Γ₁ - Γ₁s)) + (Q₁eq t * Sig₁).trace := by
        simpa [K₁, Γ₁s] using hsq
      linarith
    · intro Γ₂ Sig₂ hSig₂ hcap₂
      have hReff : (R₂eff t).PosDef := posDef_smul_one_add hR₂ hlam_nn
      have hsq := h2_complete_square (hPsym t hsIcc) hR₂ hlam_nn x Γ₂ Sig₂
        (B₂ := B₂) (Q₂eq := Q₂eq t) (γ₂ := γ₂)
      have hup_lam : (lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t).PosSemidef := by
        have heq : lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t =
            (lam₂ t - μ₂ t) • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) +
            (μ₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t) := by
          rw [sub_smul]; abel
        rw [heq]
        exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (le_max_right 0 (μ₂ t)))).add
          (hspec t hsIcc).2.2
      have hneg : ((Q₂eq t - lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)) * Sig₂).trace =
          -((lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t) * Sig₂).trace := by
        rw [← Matrix.trace_neg, ← Matrix.neg_mul, neg_sub]
      rw [hneg] at hsq
      have ht1 : 0 ≤ lam₂ t * (γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂ ⬝ᵥ Γ₂ - Sig₂.trace) :=
        mul_nonneg hlam_nn (by linarith)
      have ht2 : 0 ≤ (Γ₂ - Γ₂s) ⬝ᵥ (R₂eff t *ᵥ (Γ₂ - Γ₂s)) := by
        simpa using hReff.posSemidef.dotProduct_mulVec_nonneg (Γ₂ - Γ₂s)
      have ht3 : 0 ≤ ((lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t) * Sig₂).trace :=
        psd_trace_mul_nonneg hup_lam hSig₂
      have : 2 * (x ⬝ᵥ (P t *ᵥ (B₂ *ᵥ Γ₂))) - Γ₂ ⬝ᵥ (R₂ *ᵥ Γ₂) + (Q₂eq t * Sig₂).trace +
          lam₂ t * (γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂ ⬝ᵥ Γ₂ - Sig₂.trace) =
          x ⬝ᵥ ((P t * B₂ * (R₂eff t)⁻¹ * B₂ᵀ * P t) *ᵥ x) + lam₂ t * γ₂ ^ 2 * (x ⬝ᵥ x) -
          (Γ₂ - Γ₂s) ⬝ᵥ (R₂eff t *ᵥ (Γ₂ - Γ₂s)) -
          ((lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t) * Sig₂).trace := by
        linarith [hsq]
      linarith
  -- Part (6b): Feasibility of optimal moments for any S ⪰ 0
  · intro t ht' S hS
    dsimp only
    have htrW1 : (K₁ t * S * (K₁ t)ᵀ).trace ≤ γ₁ ^ 2 * S.trace := by
      have h1 : 0 ≤ ((γ₁ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) -
          P t * B₁ * R₁⁻¹ * R₁⁻¹ * B₁ᵀ * P t) * S).trace :=
        psd_trace_mul_nonneg (hcap t ht').1 hS
      rw [← hK₁_sq t ht', Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul] at h1
      have hcyc : ((K₁ t)ᵀ * K₁ t * S).trace = (K₁ t * S * (K₁ t)ᵀ).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      linarith
    have htrW2 : (K₂ t * S * (K₂ t)ᵀ).trace ≤ γ₂ ^ 2 * S.trace := by
      have h1 : 0 ≤ ((γ₂ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) -
          P t * B₂ * (R₂eff t)⁻¹ * (R₂eff t)⁻¹ * B₂ᵀ * P t) * S).trace :=
        psd_trace_mul_nonneg (hcap t ht').2 hS
      rw [← hK₂_sq t ht', Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul] at h1
      have hcyc : ((K₂ t)ᵀ * K₂ t * S).trace = (K₂ t * S * (K₂ t)ᵀ).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      linarith
    refine ⟨opt_block_psd hS (K₁ t), by simpa using htrW1, opt_block_psd hS (K₂ t), ?_, ?_⟩
    · split_ifs
      · exact (psd_vecMulVec (v₂ t)).smul (sub_nonneg.mpr htrW2)
      · exact Matrix.PosSemidef.zero
    · split_ifs with hμ
      · have hd2 : 0 < d₂ := by
          by_contra hd0; push Not at hd0
          have := (hspec t ht').2.1 (Nat.eq_zero_of_le_zero hd0); linarith
        rw [Matrix.trace_smul, Matrix.trace_vecMulVec, ((hspec t ht').1 hd2).1,
          smul_eq_mul, mul_one]; linarith
      · simpa using htrW2
  -- Part (6c): Moment-Lyapunov saddle-point verification
  · intro x₀ S M₁ W₁ Sig₁ M₂ W₂ Sig₂ S_rhs h_mom J_mom hSt0 hadm hScont hSderiv hh_int hd_int
      opt₁ opt₂
    have hf_cont : ContinuousOn (fun t => (P t * S t).trace) (Icc t₀ T) := by
      have : (fun t => (P t * S t).trace) =
          fun t => ∑ i : Fin d, ∑ j : Fin d, P t i j * S t j i := by
        ext t; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [this]
      exact continuousOn_finsetSum (s := Finset.univ) fun i _ =>
        continuousOn_finsetSum (s := Finset.univ) fun j _ =>
          (hPcont i j).mul (hScont j i)
    have hftc : ∫ t in t₀..T, (P' t * S t + P t * S_rhs t).trace =
        (P T * S T).trace - (P t₀ * S t₀).trace :=
      integral_eq_sub_diff_finset ht hf_cont
        (fun t ht' hsF => hasDerivAt_trace_mul (hPderiv t ht' hsF) (hSderiv t ht' hsF)) hd_int
    have hJ_eq : J_mom - x₀ ⬝ᵥ (P t₀ *ᵥ x₀) =
        ∫ t in t₀..T, (h_mom t + (P' t * S t + P t * S_rhs t).trace) := by
      rw [intervalIntegral.integral_add hh_int hd_int, hftc, hPT, hSt0, tr_vecMulVec_mul]
      dsimp only [J_mom]; ring
    -- Pointwise decomposition h_mom + d/dt tr(P S) = T₁ + T₂
    have hdecomp : ∀ t ∈ Ioo t₀ T, t ∉ F →
        let T₁ := (R₁ * (K₁ t * S t * (K₁ t)ᵀ - K₁ t * M₁ t - (M₁ t)ᵀ * (K₁ t)ᵀ + W₁ t)).trace +
          (Q₁eq t * Sig₁ t).trace
        let T₂ := -((R₂eff t * (K₂ t * S t * (K₂ t)ᵀ - K₂ t * M₂ t - (M₂ t)ᵀ * (K₂ t)ᵀ + W₂ t)).trace) -
          ((lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t) * Sig₂ t).trace -
          lam₂ t * (γ₂ ^ 2 * (S t).trace - (W₂ t).trace - (Sig₂ t).trace)
        h_mom t + (P' t * S t + P t * S_rhs t).trace = T₁ + T₂ ∧
        0 ≤ T₁ ∧ T₂ ≤ 0 := by
      intro t ht' hsF
      have hsIcc : t ∈ Icc t₀ T := Ioo_subset_Icc_self ht'
      have ha := hadm t hsIcc
      exact moment_decomp A B₁ B₂ Q R₁ R₂ γ₂ (δ_π t) (P t) (P' t) (S t) (μ₂ t)
        (M₁ t) (W₁ t) (Sig₁ t) (M₂ t) (W₂ t) (Sig₂ t)
        hR₁ hR₂ (hδ t hsIcc) (hPsym t hsIcc) (hP_psd t hsIcc) (hQ₁_pd t hsIcc)
        (hspec t hsIcc).2.2 (hGRDE t ht' hsF) ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1
        ha.2.2.2.2.2.2
    have hT1_zero : opt₁ → ∀ t ∈ Ioo t₀ T, t ∉ F →
        (R₁ * (K₁ t * S t * (K₁ t)ᵀ - K₁ t * M₁ t - (M₁ t)ᵀ * (K₁ t)ᵀ + W₁ t)).trace +
        (Q₁eq t * Sig₁ t).trace = 0 := by
      intro ho t ht' hsF
      rcases ho t ht' hsF with ⟨hM, hW, hSig⟩
      rw [hM, hW, hSig]
      have h0 : K₁ t * S t * (K₁ t)ᵀ - K₁ t * (S t * (K₁ t)ᵀ) -
          (S t * (K₁ t)ᵀ)ᵀ * (K₁ t)ᵀ + K₁ t * S t * (K₁ t)ᵀ = 0 := by
        simp [Matrix.transpose_mul, herm_tr (hadm t (Ioo_subset_Icc_self ht')).1.1,
          Matrix.mul_assoc]
      rw [h0]; simp
    have hT2_zero : opt₂ → ∀ t ∈ Ioo t₀ T, t ∉ F →
        -((R₂eff t * (K₂ t * S t * (K₂ t)ᵀ - K₂ t * M₂ t - (M₂ t)ᵀ * (K₂ t)ᵀ + W₂ t)).trace) -
        ((lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t) * Sig₂ t).trace -
        lam₂ t * (γ₂ ^ 2 * (S t).trace - (W₂ t).trace - (Sig₂ t).trace) = 0 := by
      intro ho t ht' hsF
      have hsIcc : t ∈ Icc t₀ T := Ioo_subset_Icc_self ht'
      rcases ho t ht' hsF with ⟨hM, hW, hSig⟩
      have h0 : K₂ t * S t * (K₂ t)ᵀ - K₂ t * M₂ t - (M₂ t)ᵀ * (K₂ t)ᵀ + W₂ t = 0 := by
        rw [hM, hW]
        simp [Matrix.transpose_mul, herm_tr (hadm t hsIcc).1.1, Matrix.mul_assoc]
      rw [h0, Matrix.mul_zero, Matrix.trace_zero, neg_zero, zero_sub, hSig]
      dsimp only [lam₂]
      split_ifs with hμ
      · have hd2 : 0 < d₂ := by
          by_contra hd0; push Not at hd0
          have := (hspec t hsIcc).2.1 (Nat.eq_zero_of_le_zero hd0); linarith
        rw [max_eq_right hμ.le, Matrix.mul_smul, Matrix.trace_smul, tr_vecMulVec_mul,
          Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          ((hspec t hsIcc).1 hd2).2, sub_self, dotProduct_zero, smul_eq_mul, mul_zero,
          Matrix.trace_smul, Matrix.trace_vecMulVec, ((hspec t hsIcc).1 hd2).1,
          smul_eq_mul, mul_one]
        ring
      · rw [max_eq_left (le_of_not_gt hμ)]; simp
    refine ⟨?_, ?_, ?_⟩
    · intro ho1
      have hle : J_mom - x₀ ⬝ᵥ (P t₀ *ᵥ x₀) ≤ 0 := by
        rw [hJ_eq]
        have := integral_nonneg_diff_finset (F := F) ht
          (g := fun t => -(h_mom t + (P' t * S t + P t * S_rhs t).trace))
          (fun t ht' hsF => by
            rcases hdecomp t ht' hsF with ⟨heq, _, hT2⟩
            rw [heq, hT1_zero ho1 t ht' hsF]; linarith)
        rw [intervalIntegral.integral_neg] at this; linarith
      linarith
    · intro ho2
      have hge : 0 ≤ J_mom - x₀ ⬝ᵥ (P t₀ *ᵥ x₀) := by
        rw [hJ_eq]
        exact integral_nonneg_diff_finset (F := F) ht (fun t ht' hsF => by
          rcases hdecomp t ht' hsF with ⟨heq, hT1, _⟩
          rw [heq, hT2_zero ho2 t ht' hsF]; linarith)
      linarith
    · intro ho1 ho2
      have h0 : J_mom - x₀ ⬝ᵥ (P t₀ *ᵥ x₀) = 0 := by
        rw [hJ_eq]
        have h1 : ∫ t in t₀..T, (h_mom t + (P' t * S t + P t * S_rhs t).trace) =
            ∫ t in t₀..T, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_ae
          have hF0 : volume ((F : Set ℝ)) = 0 := F.finite_toSet.measure_zero volume
          have hnotF : ∀ᵐ t ∂volume, t ∉ (F : Set ℝ) := by rw [ae_iff]; simpa using hF0
          have hnotT : ∀ᵐ t ∂volume, t ≠ T := by rw [ae_iff]; simp
          filter_upwards [hnotF, hnotT] with t htF htT htmem
          rw [uIoc_of_le ht] at htmem
          have htIoo : t ∈ Ioo t₀ T := ⟨htmem.1, lt_of_le_of_ne htmem.2 htT⟩
          rcases hdecomp t htIoo htF with ⟨heq, _, _⟩
          rw [heq, hT1_zero ho1 t htIoo htF, hT2_zero ho2 t htIoo htF, add_zero]
        simpa using h1
      linarith
  -- Part (7): Zero-delay classical LQ degeneration
  · intro t ht' hδ0
    have hQ2 : Q₂eq t = -R₂ := by simp [Q₂eq, hδ0]
    have hμle : μ₂ t ≤ 0 := by
      by_cases hd2 : 0 < d₂
      · have h1 := ((hspec t ht').1 hd2)
        rw [hQ2, Matrix.neg_mulVec] at h1
        have hdot : μ₂ t = -(v₂ t ⬝ᵥ (R₂ *ᵥ v₂ t)) := by
          have := congrArg (v₂ t ⬝ᵥ ·) h1.2
          simpa [dotProduct_smul, smul_eq_mul, h1.1, dotProduct_neg] using this.symm
        have hvne : v₂ t ≠ 0 := by intro h0; have := h1.1; simp [h0] at this
        have hpos : 0 < v₂ t ⬝ᵥ (R₂ *ᵥ v₂ t) := by simpa using hR₂.dotProduct_mulVec_pos hvne
        linarith
      · exact (hspec t ht').2.1 (Nat.eq_zero_of_le_zero (le_of_not_gt hd2))
    have hlam0 : lam₂ t = 0 := max_eq_left hμle
    refine ⟨hQ2, hlam0, fun x => by simp [not_lt.mpr hμle], ?_⟩
    simp [P_rhs, R₂eff, hlam0]

end OMA.P_arxiv_2605_30886_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30886_c2.main :=
  ⟨OMA.P_arxiv_2605_30886_c2.parent_lemma, OMA.P_arxiv_2605_30886_c2.main_theorem⟩
