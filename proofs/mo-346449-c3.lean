import OMAStatements.S_mo_346449_c3

namespace OMA.S_mo_346449_c3.Proof

open Matrix

section SpectralHelpers

lemma dotProduct_self_eq_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ x = ∑ i, (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) i) ^ 2 := by
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have h1 : x ⬝ᵥ x = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, v, Real.norm_eq_abs, sq]
  rw [h1, ← hM.eigenvectorBasis.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

lemma dotProduct_mulVec_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = ∑ i, hM.eigenvalues i * (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) i) ^ 2 := by
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  let c := hM.eigenvectorBasis.repr v
  have hv : v = ∑ i, c i • hM.eigenvectorBasis i := (hM.eigenvectorBasis.sum_repr v).symm
  have hx : x = ∑ i, c i • (hM.eigenvectorBasis i).ofLp := by
    have := congrArg WithLp.ofLp hv
    simpa [v] using this
  have hMx : M *ᵥ x = ∑ i, (c i * hM.eigenvalues i) • (hM.eigenvectorBasis i).ofLp := by
    conv_lhs => rw [hx]
    simp only [mulVec_sum, mulVec_smul, hM.mulVec_eigenvectorBasis, smul_smul]
  have hdot : ∀ i j : ι,
      (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis j).ofLp = if i = j then 1 else 0 := by
    intro i j
    have horth := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal i j
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using horth
  calc
    x ⬝ᵥ (M *ᵥ x)
        = (∑ i, c i • (hM.eigenvectorBasis i).ofLp) ⬝ᵥ
            (∑ j, (c j * hM.eigenvalues j) • (hM.eigenvectorBasis j).ofLp) := by
          conv_lhs => rw [hMx, hx]
    _ = ∑ i, hM.eigenvalues i * (c i) ^ 2 := by
          rw [sum_dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dotProduct_sum]
          simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hdot, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring

lemma leastEigenvalue_le_of_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Nonempty ι) {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (i : ι) :
    leastEigenvalue hι hM ≤ hM.eigenvalues i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma eigenvalue_le_greatestEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Nonempty ι) {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (i : ι) :
    hM.eigenvalues i ≤ greatestEigenvalue hι hM :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma leastEigenvalue_mul_dotProduct_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Nonempty ι) {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x : ι → ℝ) :
    leastEigenvalue hι hM * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_self_eq_sum_sq hM x, dotProduct_mulVec_eq_sum_eigenvalues hM x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (leastEigenvalue_le_of_eigenvalue hι hM i) (sq_nonneg _)

lemma dotProduct_mulVec_le_greatestEigenvalue_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Nonempty ι) {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ greatestEigenvalue hι hM * (x ⬝ᵥ x) := by
  rw [dotProduct_self_eq_sum_sq hM x, dotProduct_mulVec_eq_sum_eigenvalues hM x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (eigenvalue_le_greatestEigenvalue hι hM i) (sq_nonneg _)

lemma exists_unit_vec_leastEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Nonempty ι) {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    ∃ x : ι → ℝ, x ⬝ᵥ x = 1 ∧ M *ᵥ x = leastEigenvalue hι hM • x ∧
      x ⬝ᵥ (M *ᵥ x) = leastEigenvalue hι hM := by
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image hM.eigenvalues)
    (Finset.univ_nonempty.image _))
  have h1 : (hM.eigenvectorBasis y).ofLp ⬝ᵥ (hM.eigenvectorBasis y).ofLp = 1 := by
    have horth := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal y y
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
    exact horth
  have h2 : M *ᵥ (hM.eigenvectorBasis y).ofLp =
      leastEigenvalue hι hM • (hM.eigenvectorBasis y).ofLp := by
    rw [hM.mulVec_eigenvectorBasis, hy]
    rfl
  refine ⟨(hM.eigenvectorBasis y).ofLp, h1, h2, ?_⟩
  rw [h2, dotProduct_smul, smul_eq_mul, h1, mul_one]

lemma exists_unit_vec_greatestEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Nonempty ι) {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    ∃ x : ι → ℝ, x ⬝ᵥ x = 1 ∧ M *ᵥ x = greatestEigenvalue hι hM • x ∧
      x ⬝ᵥ (M *ᵥ x) = greatestEigenvalue hι hM := by
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image hM.eigenvalues)
    (Finset.univ_nonempty.image _))
  have h1 : (hM.eigenvectorBasis y).ofLp ⬝ᵥ (hM.eigenvectorBasis y).ofLp = 1 := by
    have horth := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal y y
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
    exact horth
  have h2 : M *ᵥ (hM.eigenvectorBasis y).ofLp =
      greatestEigenvalue hι hM • (hM.eigenvectorBasis y).ofLp := by
    rw [hM.mulVec_eigenvectorBasis, hy]
    rfl
  refine ⟨(hM.eigenvectorBasis y).ofLp, h1, h2, ?_⟩
  rw [h2, dotProduct_smul, smul_eq_mul, h1, mul_one]

lemma posDef_leastEigenvalue_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Nonempty ι) {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    0 < leastEigenvalue hι hM.isHermitian := by
  unfold leastEigenvalue
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image hM.isHermitian.eigenvalues) (Finset.univ_nonempty.image _))
  rw [← hy]
  exact hM.eigenvalues_pos y

lemma posDef_sub_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {μ : ℝ} (hμ : μ ≤ 0) :
    (A - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have hH : (A - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    hA.isHermitian.sub (Matrix.isHermitian_one.smul (by rw [IsSelfAdjoint, star_trivial]))
  refine ⟨hH, fun {x} hx => ?_⟩
  have hpos : 0 < x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj := hA.2 hx
  have hsum : (x.sum fun i xi => x.sum fun j xj =>
        star xi * (A - μ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * xj) =
      (x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj) -
        μ * (x.sum fun i xi => xi * xi) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      star_trivial, mul_sub, sub_mul]
    simp only [Finsupp.sum, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, hi, ↓reduceIte]
    ring
  have hsq : 0 < x.sum fun i xi => xi * xi := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
    refine Finset.sum_pos' (fun j _ => mul_self_nonneg (x j)) ⟨i, hi, ?_⟩
    exact mul_self_pos.mpr (Finsupp.mem_support_iff.mp hi)
  rw [hsum]
  nlinarith

lemma dotProduct_shifted_inv_eq_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {μ : ℝ} (hμ : μ ≤ 0) (w : Fin n → ℝ) :
    w ⬝ᵥ ((A - μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ w) =
      ∑ i, (hA.isHermitian.eigenvalues i - μ)⁻¹ *
        (hA.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 w) i) ^ 2 := by
  let M := A - μ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hM : M.PosDef := posDef_sub_smul_one hA hμ
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  let c := hA.isHermitian.eigenvectorBasis.repr v
  have hv : v = ∑ i, c i • hA.isHermitian.eigenvectorBasis i :=
    (hA.isHermitian.eigenvectorBasis.sum_repr v).symm
  have hw : w = ∑ i, c i • (hA.isHermitian.eigenvectorBasis i).ofLp := by
    have := congrArg WithLp.ofLp hv
    simpa [v] using this
  let z : Fin n → ℝ :=
    ∑ i, (c i * (hA.isHermitian.eigenvalues i - μ)⁻¹) • (hA.isHermitian.eigenvectorBasis i).ofLp
  have hMz : M *ᵥ z = w := by
    have heig : ∀ i : Fin n,
        M *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp =
          (hA.isHermitian.eigenvalues i - μ) • (hA.isHermitian.eigenvectorBasis i).ofLp := by
      intro i
      simp only [M, sub_mulVec, smul_mulVec, one_mulVec, hA.isHermitian.mulVec_eigenvectorBasis,
        sub_smul]
    simp only [z, mulVec_sum, mulVec_smul, heig, smul_smul]
    rw [hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : hA.isHermitian.eigenvalues i - μ ≠ 0 := by
      have := hA.eigenvalues_pos i
      linarith
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
  have hz_eq : M⁻¹ *ᵥ w = z := by
    rw [← hMz, mulVec_mulVec, nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'), one_mulVec]
  have hdot : ∀ i j : Fin n,
      (hA.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ (hA.isHermitian.eigenvectorBasis j).ofLp =
        if i = j then 1 else 0 := by
    intro i j
    have horth := orthonormal_iff_ite.mp hA.isHermitian.eigenvectorBasis.orthonormal i j
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using horth
  calc
    w ⬝ᵥ (M⁻¹ *ᵥ w)
        = (∑ i, c i • (hA.isHermitian.eigenvectorBasis i).ofLp) ⬝ᵥ
            (∑ j, (c j * (hA.isHermitian.eigenvalues j - μ)⁻¹) •
              (hA.isHermitian.eigenvectorBasis j).ofLp) := by
          conv_lhs => rw [hz_eq, hw]
    _ = ∑ i, (hA.isHermitian.eigenvalues i - μ)⁻¹ * (c i) ^ 2 := by
          rw [sum_dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dotProduct_sum]
          simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hdot, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring

end SpectralHelpers

section ShiftedAndRankHelpers

lemma inv_sub_le_inv_sub_of_le {a x μ : ℝ} (ha : 0 < a) (hax : a ≤ x) (hμ : μ ≤ 0) :
    (x - μ)⁻¹ ≤ (a - μ)⁻¹ := by
  have haμ : 0 < a - μ := by linarith
  exact (inv_le_inv₀ (by linarith) haμ).mpr (by linarith)

lemma shifted_inv_lower_bound {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {μ : ℝ} (hμ : μ ≤ 0) (w : Fin n → ℝ) :
    (greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian - μ)⁻¹ * (w ⬝ᵥ w) ≤
      w ⬝ᵥ ((A - μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ w) := by
  rw [dotProduct_self_eq_sum_sq hA.isHermitian w, dotProduct_shifted_inv_eq_sum hA hμ w,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi_pos : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
  have hib : hA.isHermitian.eigenvalues i ≤ greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian :=
    eigenvalue_le_greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian i
  exact mul_le_mul_of_nonneg_right (inv_sub_le_inv_sub_of_le hi_pos hib hμ) (sq_nonneg _)

lemma shifted_inv_upper_bound {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {μ : ℝ} (hμ : μ ≤ 0) (w : Fin n → ℝ) :
    w ⬝ᵥ ((A - μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ w) ≤
      (leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian - μ)⁻¹ * (w ⬝ᵥ w) := by
  rw [dotProduct_self_eq_sum_sq hA.isHermitian w, dotProduct_shifted_inv_eq_sum hA hμ w,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have ha : 0 < leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian :=
    posDef_leastEigenvalue_pos ⟨⟨0, hn⟩⟩ hA
  have hai : leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian ≤ hA.isHermitian.eigenvalues i :=
    leastEigenvalue_le_of_eigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian i
  exact mul_le_mul_of_nonneg_right (inv_sub_le_inv_sub_of_le ha hai hμ) (sq_nonneg _)

lemma shifted_inv_lower_bound_inv {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {μ : ℝ} (hμ : μ ≤ 0) (w : Fin n → ℝ) :
    (leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian /
        (leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian - μ)) * (w ⬝ᵥ (A⁻¹ *ᵥ w)) ≤
      w ⬝ᵥ ((A - μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ w) := by
  have h0 := dotProduct_shifted_inv_eq_sum hA (le_refl 0) w
  simp only [zero_smul, sub_zero] at h0
  rw [h0, dotProduct_shifted_inv_eq_sum hA hμ w, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have ha : 0 < leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian :=
    posDef_leastEigenvalue_pos ⟨⟨0, hn⟩⟩ hA
  have hai : leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian ≤ hA.isHermitian.eigenvalues i :=
    leastEigenvalue_le_of_eigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian i
  have hi : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
  have hle : (leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian /
      (leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian - μ)) * (hA.isHermitian.eigenvalues i)⁻¹ ≤
      (hA.isHermitian.eigenvalues i - μ)⁻¹ := by
    have h1 : 0 < leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian - μ := by linarith
    have h2 : 0 < hA.isHermitian.eigenvalues i - μ := by linarith
    field_simp [h1.ne', h2.ne', hi.ne']
    nlinarith
  calc
    (leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian /
        (leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian - μ)) *
        ((hA.isHermitian.eigenvalues i)⁻¹ *
          (hA.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 w)).ofLp i ^ 2)
        = ((leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian /
            (leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian - μ)) * (hA.isHermitian.eigenvalues i)⁻¹) *
            (hA.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 w)).ofLp i ^ 2 := by ring
    _ ≤ (hA.isHermitian.eigenvalues i - μ)⁻¹ *
          (hA.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 w)).ofLp i ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)

lemma shifted_inv_upper_bound_inv {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {μ : ℝ} (hμ : μ ≤ 0) (w : Fin n → ℝ) :
    w ⬝ᵥ ((A - μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ w) ≤
      (greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian /
        (greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian - μ)) * (w ⬝ᵥ (A⁻¹ *ᵥ w)) := by
  have h0 := dotProduct_shifted_inv_eq_sum hA (le_refl 0) w
  simp only [zero_smul, sub_zero] at h0
  rw [h0, dotProduct_shifted_inv_eq_sum hA hμ w, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hib : hA.isHermitian.eigenvalues i ≤ greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian :=
    eigenvalue_le_greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian i
  have hi : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
  have hb : 0 < greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian := lt_of_lt_of_le hi hib
  have hle : (hA.isHermitian.eigenvalues i - μ)⁻¹ ≤
      (greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian /
        (greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian - μ)) * (hA.isHermitian.eigenvalues i)⁻¹ := by
    have h1 : 0 < greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian - μ := by linarith
    have h2 : 0 < hA.isHermitian.eigenvalues i - μ := by linarith
    field_simp [h1.ne', h2.ne', hi.ne']
    nlinarith
  calc
    (hA.isHermitian.eigenvalues i - μ)⁻¹ *
        (hA.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 w)).ofLp i ^ 2
        ≤ ((greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian /
            (greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian - μ)) *
            (hA.isHermitian.eigenvalues i)⁻¹) *
            (hA.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 w)).ofLp i ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ = (greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian /
            (greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian - μ)) *
          ((hA.isHermitian.eigenvalues i)⁻¹ *
            (hA.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 w)).ofLp i ^ 2) := by ring

lemma transpose_mulVec_injective_of_rank {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : B.rank = m) : Function.Injective (fun y : Fin m → ℝ => Bᵀ *ᵥ y) := by
  have hr : Bᵀ.rank = m := by rw [Matrix.rank_transpose, hB]
  have hfin : Module.finrank ℝ (LinearMap.range Bᵀ.mulVecLin) = m := by
    simpa [Matrix.rank] using hr
  have hker : Module.finrank ℝ (LinearMap.ker Bᵀ.mulVecLin) = 0 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
    rw [hfin, Module.finrank_fin_fun] at hsum
    omega
  rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot] at hker
  exact hker

lemma surjective_transpose_mulVec_of_rank_eq {m n : ℕ} (hmn : m = n)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.rank = m) :
    Function.Surjective (fun y : Fin m → ℝ => Bᵀ *ᵥ y) := by
  have hinj : Function.Injective Bᵀ.mulVecLin := transpose_mulVec_injective_of_rank hB
  have hdim : Module.finrank ℝ (Fin m → ℝ) = Module.finrank ℝ (Fin n → ℝ) := by
    simp [hmn]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj

lemma rank_eq_of_transpose_mulVec_inj {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hinj : Function.Injective (fun y : Fin m → ℝ => Bᵀ *ᵥ y)) : B.rank = m := by
  rw [← Matrix.rank_transpose]
  change Module.finrank ℝ (LinearMap.range Bᵀ.mulVecLin) = m
  have hker : LinearMap.ker Bᵀ.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hsum := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hsum
  exact hsum

lemma gram_dotProduct_pos_of_rank {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : B.rank = m) {y : Fin m → ℝ} (hy : y ≠ 0) :
    0 < y ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
  have hwy : Bᵀ *ᵥ y ≠ 0 := by
    intro h
    apply hy
    exact transpose_mulVec_injective_of_rank hB (by simpa using h)
  have heq : y ⬝ᵥ ((B * Bᵀ) *ᵥ y) = (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  rw [heq]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hwy
  refine Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

lemma neg_root_le_of_sq_sub_mul_sub_le {α β μ : ℝ}
    (hle : μ ^ 2 - α * μ - β ≤ 0) :
    (α - Real.sqrt (α ^ 2 + 4 * β)) / 2 ≤ μ := by
  have hsq : |2 * μ - α| ^ 2 ≤ α ^ 2 + 4 * β := by
    rw [sq_abs]
    nlinarith
  have hsqrt : |2 * μ - α| ≤ Real.sqrt (α ^ 2 + 4 * β) := Real.le_sqrt_of_sq_le hsq
  have hle2 : -(2 * μ - α) ≤ Real.sqrt (α ^ 2 + 4 * β) :=
    le_trans (neg_le_abs _) hsqrt
  linarith

lemma le_neg_root_of_le_sq_sub_mul_sub {α β μ : ℝ} (hα : 0 < α)
    (hμ : μ < 0) (hle : 0 ≤ μ ^ 2 - α * μ - β) :
    μ ≤ (α - Real.sqrt (α ^ 2 + 4 * β)) / 2 := by
  have hsq : α ^ 2 + 4 * β ≤ (2 * μ - α) ^ 2 := by nlinarith
  have hneg : 2 * μ - α < 0 := by linarith
  have hsqrt : Real.sqrt (α ^ 2 + 4 * β) ≤ Real.sqrt ((2 * μ - α) ^ 2) := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, abs_of_neg hneg] at hsqrt
  linarith

end ShiftedAndRankHelpers

section Part1

lemma schur_dotProduct_eq {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    y ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ y) = (Bᵀ *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ y)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

lemma gram_dotProduct_eq {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    y ⬝ᵥ ((B * Bᵀ) *ᵥ y) = (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

lemma saddle_mulVec_elim {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) (y : Fin m → ℝ) :
    saddleMatrix A B *ᵥ Sum.elim u y = Sum.elim (A *ᵥ u + Bᵀ *ᵥ y) (B *ᵥ u) := by
  ext x
  cases x with
  | inl i =>
    simp [saddleMatrix, mulVec, dotProduct, Fintype.sum_sum_type]
  | inr j =>
    simp [saddleMatrix, mulVec, dotProduct, Fintype.sum_sum_type]

lemma transpose_mulVec_dotProduct {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (u : Fin n → ℝ) :
    (Bᵀ *ᵥ y) ⬝ᵥ u = y ⬝ᵥ (B *ᵥ u) := by
  rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

lemma u_dotProduct_transpose_mulVec {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (y : Fin m → ℝ) :
    u ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ (B *ᵥ u) := by
  rw [dotProduct_comm, transpose_mulVec_dotProduct]

lemma dotProduct_elim {m n : ℕ} (u₁ u₂ : Fin n → ℝ) (y₁ y₂ : Fin m → ℝ) :
    Sum.elim u₁ y₁ ⬝ᵥ Sum.elim u₂ y₂ = u₁ ⬝ᵥ u₂ + y₁ ⬝ᵥ y₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

lemma part1_schur_gram_bounds
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.PosDef) (hB : B.rank = m) :
    let a := leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
    let b := greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
    let s := leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
    let Smax := greatestEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
    let q := leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
    let Q := greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
    0 < s ∧ a * s ≤ q ∧ q ≤ b * s ∧ a * Smax ≤ Q ∧ Q ≤ b * Smax ∧
      ((q ≤ a ^ 2 ∨ (m = n ∧ Q ≤ a * b)) → s ≤ a) := by
  dsimp only
  set a := leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
  set b := greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
  set s := leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
  set Smax := greatestEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
  set q := leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
  set Q := greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
  have ha_pos : 0 < a := posDef_leastEigenvalue_pos ⟨⟨0, hn⟩⟩ hA
  have hab : a ≤ b := le_trans
    (leastEigenvalue_le_of_eigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian ⟨0, hn⟩)
    (eigenvalue_le_greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian ⟨0, hn⟩)
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hq_pos : 0 < q := by
    obtain ⟨y, hy1, _, hyq⟩ := exists_unit_vec_leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, dotProduct_zero] at hy1
      norm_num at hy1
    dsimp only [q]
    rw [← hyq]
    exact gram_dotProduct_pos_of_rank hB hy0
  have hqQ : q ≤ Q := le_trans
    (leastEigenvalue_le_of_eigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) ⟨0, hm⟩)
    (eigenvalue_le_greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) ⟨0, hm⟩)
  have hQ_pos : 0 < Q := lt_of_lt_of_le hq_pos hqQ
  have hschur_lb : ∀ y : Fin m → ℝ, b⁻¹ * (y ⬝ᵥ ((B * Bᵀ) *ᵥ y)) ≤ y ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ y) := by
    intro y
    rw [schur_dotProduct_eq, gram_dotProduct_eq]
    have h := shifted_inv_lower_bound hn hA (le_refl 0) (Bᵀ *ᵥ y)
    simpa [a, b] using h
  have hschur_ub : ∀ y : Fin m → ℝ, y ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ y) ≤ a⁻¹ * (y ⬝ᵥ ((B * Bᵀ) *ᵥ y)) := by
    intro y
    rw [schur_dotProduct_eq, gram_dotProduct_eq]
    have h := shifted_inv_upper_bound hn hA (le_refl 0) (Bᵀ *ᵥ y)
    simpa [a, b] using h
  have hs_pos : 0 < s := by
    obtain ⟨y, hy1, _, hys⟩ := exists_unit_vec_leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
    have h1 := hschur_lb y
    have h2 := leastEigenvalue_mul_dotProduct_le ⟨⟨0, hm⟩⟩ (gramHermitian B) y
    rw [hy1, mul_one] at h2
    rw [hys] at h1
    have hqb : 0 < b⁻¹ * q := mul_pos (inv_pos.mpr hb_pos) hq_pos
    have hle : b⁻¹ * q ≤ s := le_trans (mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hb_pos).le) h1
    exact lt_of_lt_of_le hqb hle
  have has_le_q : a * s ≤ q := by
    obtain ⟨y, hy1, _, hyq⟩ := exists_unit_vec_leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
    have h1 := hschur_ub y
    have h2 := leastEigenvalue_mul_dotProduct_le ⟨⟨0, hm⟩⟩ (schurHermitian hA B) y
    rw [hy1, mul_one] at h2
    rw [hyq] at h1
    have hle : s ≤ a⁻¹ * q := le_trans h2 h1
    calc a * s ≤ a * (a⁻¹ * q) := mul_le_mul_of_nonneg_left hle ha_pos.le
    _ = q := by rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul]
  have hq_le_bs : q ≤ b * s := by
    obtain ⟨y, hy1, _, hys⟩ := exists_unit_vec_leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
    have h1 := hschur_lb y
    have h2 := leastEigenvalue_mul_dotProduct_le ⟨⟨0, hm⟩⟩ (gramHermitian B) y
    rw [hy1, mul_one] at h2
    rw [hys] at h1
    have hle : b⁻¹ * q ≤ s := le_trans (mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hb_pos).le) h1
    calc q = b * (b⁻¹ * q) := by rw [← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul]
    _ ≤ b * s := mul_le_mul_of_nonneg_left hle hb_pos.le
  have haS_le_Q : a * Smax ≤ Q := by
    obtain ⟨y, hy1, _, hyS⟩ := exists_unit_vec_greatestEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
    have h1 := hschur_ub y
    have h2 := dotProduct_mulVec_le_greatestEigenvalue_mul ⟨⟨0, hm⟩⟩ (gramHermitian B) y
    rw [hy1, mul_one] at h2
    rw [hyS] at h1
    have hle : Smax ≤ a⁻¹ * Q := le_trans h1 (mul_le_mul_of_nonneg_left h2 (inv_pos.mpr ha_pos).le)
    calc a * Smax ≤ a * (a⁻¹ * Q) := mul_le_mul_of_nonneg_left hle ha_pos.le
    _ = Q := by rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul]
  have hQ_le_bS : Q ≤ b * Smax := by
    obtain ⟨y, hy1, _, hyQ⟩ := exists_unit_vec_greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
    have h1 := hschur_lb y
    have h2 := dotProduct_mulVec_le_greatestEigenvalue_mul ⟨⟨0, hm⟩⟩ (schurHermitian hA B) y
    rw [hy1, mul_one] at h2
    rw [hyQ] at h1
    have hle : b⁻¹ * Q ≤ Smax := le_trans h1 h2
    calc Q = b * (b⁻¹ * Q) := by rw [← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul]
    _ ≤ b * Smax := mul_le_mul_of_nonneg_left hle hb_pos.le
  have hs_le_a_cond : (q ≤ a ^ 2 ∨ (m = n ∧ Q ≤ a * b)) → s ≤ a := by
    intro hcond
    rcases hcond with hq2 | ⟨hmn_eq, hQab⟩
    · have h1 : a * s ≤ a * a := le_trans has_le_q (by linarith)
      exact le_of_mul_le_mul_left h1 ha_pos
    · obtain ⟨v, hv1, hAv, _⟩ := exists_unit_vec_greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
      obtain ⟨y, hy⟩ := surjective_transpose_mulVec_of_rank_eq hmn_eq hB v
      dsimp only at hy
      have hAinv_v : A⁻¹ *ᵥ v = b⁻¹ • v := by
        have h1 : A⁻¹ *ᵥ (A *ᵥ v) = A⁻¹ *ᵥ (b • v) := congrArg (A⁻¹ *ᵥ ·) hAv
        rw [mulVec_mulVec, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec,
          mulVec_smul] at h1
        have h2 : b⁻¹ • v = b⁻¹ • (b • (A⁻¹ *ᵥ v)) := by rw [← h1]
        rw [smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul] at h2
        exact h2.symm
      have hyS : y ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ y) = b⁻¹ := by
        rw [schur_dotProduct_eq, hy, hAinv_v, dotProduct_smul, smul_eq_mul, hv1, mul_one]
      have hyQ : 1 ≤ Q * (y ⬝ᵥ y) := by
        have h1 := dotProduct_mulVec_le_greatestEigenvalue_mul ⟨⟨0, hm⟩⟩ (gramHermitian B) y
        rw [gram_dotProduct_eq, hy, hv1] at h1
        exact h1
      have hsy : s * (y ⬝ᵥ y) ≤ b⁻¹ := by
        have h1 := leastEigenvalue_mul_dotProduct_le ⟨⟨0, hm⟩⟩ (schurHermitian hA B) y
        rw [hyS] at h1
        exact h1
      have hsb : s ≤ Q * b⁻¹ := by
        have h1 : s * 1 ≤ s * (Q * (y ⬝ᵥ y)) := mul_le_mul_of_nonneg_left hyQ hs_pos.le
        have h2 : s * (Q * (y ⬝ᵥ y)) = Q * (s * (y ⬝ᵥ y)) := by ring
        have h3 : Q * (s * (y ⬝ᵥ y)) ≤ Q * b⁻¹ := mul_le_mul_of_nonneg_left hsy hQ_pos.le
        linarith
      have hQb : Q * b⁻¹ ≤ (a * b) * b⁻¹ := mul_le_mul_of_nonneg_right hQab (inv_pos.mpr hb_pos).le
      rw [mul_assoc, mul_inv_cancel₀ hb_pos.ne', mul_one] at hQb
      exact le_trans hsb hQb
  exact ⟨hs_pos, has_le_q, hq_le_bs, haS_le_Q, hQ_le_bS, hs_le_a_cond⟩

lemma part1_neg_eig_enclosure
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.PosDef) :
    let a := leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
    let b := greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
    let s := leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
    let Smax := greatestEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
    let q := leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
    let Q := greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
    0 < s →
    ∀ i : Fin n ⊕ Fin m,
      let μ := (saddleHermitian hA B).eigenvalues i
      μ < 0 →
      (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2 ≤ μ ∧
      μ ≤ (b - Real.sqrt (b ^ 2 + 4 * q)) / 2 ∧
      (b - Real.sqrt (b ^ 2 + 4 * b * Smax)) / 2 ≤ μ ∧
      μ ≤ (a - Real.sqrt (a ^ 2 + 4 * a * s)) / 2 ∧
      -Smax < μ ∧
      (s ≤ a → μ ≤ ((1 - Real.sqrt 5) / 2) * s) := by
  dsimp only
  intro hs_pos i hμ
  set μ := (saddleHermitian hA B).eigenvalues i
  set a := leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
  set b := greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
  set s := leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
  set Smax := greatestEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
  set q := leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
  set Q := greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
  have ha_pos : 0 < a := posDef_leastEigenvalue_pos ⟨⟨0, hn⟩⟩ hA
  have hab : a ≤ b := le_trans
    (leastEigenvalue_le_of_eigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian ⟨0, hn⟩)
    (eigenvalue_le_greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian ⟨0, hn⟩)
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hs_le_Smax : s ≤ Smax := le_trans
    (leastEigenvalue_le_of_eigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B) ⟨0, hm⟩)
    (eigenvalue_le_greatestEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B) ⟨0, hm⟩)
  have hSmax_pos : 0 < Smax := lt_of_lt_of_le hs_pos hs_le_Smax
  set z := ((saddleHermitian hA B).eigenvectorBasis i).ofLp
  have hz1 : z ⬝ᵥ z = 1 := by
    have horth := orthonormal_iff_ite.mp (saddleHermitian hA B).eigenvectorBasis.orthonormal i i
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
    exact horth
  have hCz : saddleMatrix A B *ᵥ z = μ • z := (saddleHermitian hA B).mulVec_eigenvectorBasis i
  let u : Fin n → ℝ := fun k => z (Sum.inl k)
  let y : Fin m → ℝ := fun k => z (Sum.inr k)
  have hzu : z = Sum.elim u y := by
    ext x
    cases x <;> rfl
  rw [hzu, saddle_mulVec_elim] at hCz
  have h1 : A *ᵥ u + Bᵀ *ᵥ y = μ • u := by
    ext k
    have := congrFun hCz (Sum.inl k)
    simpa using this
  have h2 : B *ᵥ u = μ • y := by
    ext k
    have := congrFun hCz (Sum.inr k)
    simpa using this
  let Mμ := A - μ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hMμ : Mμ.PosDef := posDef_sub_smul_one hA hμ.le
  have hMμ_u : Mμ *ᵥ u = -(Bᵀ *ᵥ y) := by
    simp only [Mμ, sub_mulVec, smul_mulVec, one_mulVec]
    ext k
    have := congrFun h1 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    linarith
  have hu_eq : u = -(Mμ⁻¹ *ᵥ (Bᵀ *ᵥ y)) := by
    have h3 : Mμ⁻¹ *ᵥ (Mμ *ᵥ u) = Mμ⁻¹ *ᵥ (-(Bᵀ *ᵥ y)) := congrArg (Mμ⁻¹ *ᵥ ·) hMμ_u
    rw [mulVec_mulVec, nonsing_inv_mul Mμ (isUnit_iff_ne_zero.mpr hMμ.det_pos.ne'),
      one_mulVec, mulVec_neg] at h3
    exact h3
  have hy0 : y ≠ 0 := by
    intro hy_zero
    have hu_zero : u = 0 := by simp [hu_eq, hy_zero]
    rw [hzu, dotProduct_elim, hu_zero, hy_zero, dotProduct_zero] at hz1
    norm_num at hz1
  have hyy_pos : 0 < y ⬝ᵥ y := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hy0
    refine Finset.sum_pos' (fun j _ => mul_self_nonneg _)
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  have hkey : (Bᵀ *ᵥ y) ⬝ᵥ (Mμ⁻¹ *ᵥ (Bᵀ *ᵥ y)) = -μ * (y ⬝ᵥ y) := by
    have h3 : (Bᵀ *ᵥ y) ⬝ᵥ (Mμ⁻¹ *ᵥ (Bᵀ *ᵥ y)) = -((Bᵀ *ᵥ y) ⬝ᵥ u) := by
      rw [hu_eq, dotProduct_neg, neg_neg]
    rw [h3, transpose_mulVec_dotProduct, h2, dotProduct_smul, smul_eq_mul]
    ring
  have haμ : 0 < a - μ := by linarith
  have hbμ : 0 < b - μ := by linarith
  have hQ_quad : μ ^ 2 - a * μ - Q ≤ 0 := by
    have hlb := shifted_inv_upper_bound hn hA hμ.le (Bᵀ *ᵥ y)
    rw [hkey] at hlb
    have hQ_ub := dotProduct_mulVec_le_greatestEigenvalue_mul ⟨⟨0, hm⟩⟩ (gramHermitian B) y
    rw [gram_dotProduct_eq] at hQ_ub
    have hcomb : -μ * (y ⬝ᵥ y) ≤ (a - μ)⁻¹ * (Q * (y ⬝ᵥ y)) :=
      le_trans hlb (mul_le_mul_of_nonneg_left hQ_ub (inv_pos.mpr haμ).le)
    have hdiv : -μ ≤ (a - μ)⁻¹ * Q := by
      have : -μ * (y ⬝ᵥ y) ≤ ((a - μ)⁻¹ * Q) * (y ⬝ᵥ y) := by linarith
      exact le_of_mul_le_mul_right this hyy_pos
    have hmul : -μ * (a - μ) ≤ ((a - μ)⁻¹ * Q) * (a - μ) :=
      mul_le_mul_of_nonneg_right hdiv haμ.le
    rw [mul_comm (a - μ)⁻¹ Q, mul_assoc, inv_mul_cancel₀ haμ.ne', mul_one] at hmul
    linarith
  have hq_quad : 0 ≤ μ ^ 2 - b * μ - q := by
    have hub := shifted_inv_lower_bound hn hA hμ.le (Bᵀ *ᵥ y)
    rw [hkey] at hub
    have hq_lb := leastEigenvalue_mul_dotProduct_le ⟨⟨0, hm⟩⟩ (gramHermitian B) y
    rw [gram_dotProduct_eq] at hq_lb
    have hcomb : (b - μ)⁻¹ * (q * (y ⬝ᵥ y)) ≤ -μ * (y ⬝ᵥ y) :=
      le_trans (mul_le_mul_of_nonneg_left hq_lb (inv_pos.mpr hbμ).le) hub
    have hdiv : (b - μ)⁻¹ * q ≤ -μ := by
      have : ((b - μ)⁻¹ * q) * (y ⬝ᵥ y) ≤ -μ * (y ⬝ᵥ y) := by linarith
      exact le_of_mul_le_mul_right this hyy_pos
    have hmul : ((b - μ)⁻¹ * q) * (b - μ) ≤ -μ * (b - μ) :=
      mul_le_mul_of_nonneg_right hdiv hbμ.le
    rw [mul_comm (b - μ)⁻¹ q, mul_assoc, inv_mul_cancel₀ hbμ.ne', mul_one] at hmul
    linarith
  have hSmax_quad : μ ^ 2 - b * μ - b * Smax ≤ 0 := by
    have hlb := shifted_inv_upper_bound_inv hn hA hμ.le (Bᵀ *ᵥ y)
    rw [hkey, ← schur_dotProduct_eq] at hlb
    have hS_ub := dotProduct_mulVec_le_greatestEigenvalue_mul ⟨⟨0, hm⟩⟩ (schurHermitian hA B) y
    have hcomb : -μ * (y ⬝ᵥ y) ≤ (b / (b - μ)) * (Smax * (y ⬝ᵥ y)) :=
      le_trans hlb (mul_le_mul_of_nonneg_left hS_ub (div_pos hb_pos hbμ).le)
    have hdiv : -μ ≤ (b / (b - μ)) * Smax := by
      have : -μ * (y ⬝ᵥ y) ≤ ((b / (b - μ)) * Smax) * (y ⬝ᵥ y) := by linarith
      exact le_of_mul_le_mul_right this hyy_pos
    have hmul : -μ * (b - μ) ≤ ((b / (b - μ)) * Smax) * (b - μ) :=
      mul_le_mul_of_nonneg_right hdiv hbμ.le
    rw [mul_comm (b / (b - μ)) Smax, mul_assoc, div_mul_cancel₀ _ hbμ.ne'] at hmul
    linarith
  have hs_quad : 0 ≤ μ ^ 2 - a * μ - a * s := by
    have hub := shifted_inv_lower_bound_inv hn hA hμ.le (Bᵀ *ᵥ y)
    rw [hkey, ← schur_dotProduct_eq] at hub
    have hs_lb := leastEigenvalue_mul_dotProduct_le ⟨⟨0, hm⟩⟩ (schurHermitian hA B) y
    have hcomb : (a / (a - μ)) * (s * (y ⬝ᵥ y)) ≤ -μ * (y ⬝ᵥ y) :=
      le_trans (mul_le_mul_of_nonneg_left hs_lb (div_pos ha_pos haμ).le) hub
    have hdiv : (a / (a - μ)) * s ≤ -μ := by
      have : ((a / (a - μ)) * s) * (y ⬝ᵥ y) ≤ -μ * (y ⬝ᵥ y) := by linarith
      exact le_of_mul_le_mul_right this hyy_pos
    have hmul : ((a / (a - μ)) * s) * (a - μ) ≤ -μ * (a - μ) :=
      mul_le_mul_of_nonneg_right hdiv haμ.le
    rw [mul_comm (a / (a - μ)) s, mul_assoc, div_mul_cancel₀ _ haμ.ne'] at hmul
    linarith
  have hb1 := neg_root_le_of_sq_sub_mul_sub_le hQ_quad
  have hb2 := le_neg_root_of_le_sq_sub_mul_sub hb_pos hμ hq_quad
  have hb3 : (b - Real.sqrt (b ^ 2 + 4 * b * Smax)) / 2 ≤ μ := by
    have h := neg_root_le_of_sq_sub_mul_sub_le (α := b) (β := b * Smax) (μ := μ) hSmax_quad
    simpa [mul_assoc] using h
  have hb4 : μ ≤ (a - Real.sqrt (a ^ 2 + 4 * a * s)) / 2 := by
    have h := le_neg_root_of_le_sq_sub_mul_sub ha_pos hμ (β := a * s) hs_quad
    simpa [mul_assoc] using h
  have hb5 : -Smax < μ := by
    by_contra hle
    push Not at hle
    have h1 : Smax ^ 2 ≤ μ ^ 2 := by nlinarith
    have h2 : b * Smax ≤ -b * μ := by nlinarith
    nlinarith
  have hb6 : s ≤ a → μ ≤ ((1 - Real.sqrt 5) / 2) * s := by
    intro hsa
    have hsq : (a - (1 - Real.sqrt 5) * s) ^ 2 ≤ a ^ 2 + 4 * a * s := by
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
      have h5_le : Real.sqrt 5 ≤ 3 := by
        have : Real.sqrt 5 ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        simpa using this
      have hdiff : (a ^ 2 + 4 * a * s) - (a - (1 - Real.sqrt 5) * s) ^ 2 =
          2 * (3 - Real.sqrt 5) * (a - s) * s := by
        ring_nf
        rw [h5]
        ring
      have hnn : 0 ≤ 2 * (3 - Real.sqrt 5) * (a - s) * s :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hs_pos.le
      linarith
    have hle_sqrt : a - (1 - Real.sqrt 5) * s ≤ Real.sqrt (a ^ 2 + 4 * a * s) :=
      le_trans (le_abs_self _) (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hsq))
    calc μ ≤ (a - Real.sqrt (a ^ 2 + 4 * a * s)) / 2 := hb4
      _ ≤ ((1 - Real.sqrt 5) / 2) * s := by linarith [hle_sqrt]
  exact ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩

lemma part1_saddle_bounds
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.PosDef) (hB : B.rank = m) :
    let a := leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
    let b := greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
    let Smax := greatestEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
    let Q := greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
    let c := leastEigenvalue ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B)
    (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2 ≤ c ∧
      c ≤ (b - Real.sqrt (b ^ 2 + 4 * Q)) / 2 ∧
      (b - Real.sqrt (b ^ 2 + 4 * b * Smax)) / 2 ≤ c ∧
      c ≤ (a - Real.sqrt (a ^ 2 + 4 * a * Smax)) / 2 := by
  dsimp only
  set a := leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
  set b := greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
  set s := leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
  set Smax := greatestEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
  set q := leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
  set Q := greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
  set c := leastEigenvalue ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B)
  have ha_pos : 0 < a := posDef_leastEigenvalue_pos ⟨⟨0, hn⟩⟩ hA
  have hab : a ≤ b := le_trans
    (leastEigenvalue_le_of_eigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian ⟨0, hn⟩)
    (eigenvalue_le_greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian ⟨0, hn⟩)
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have h1 := part1_schur_gram_bounds m n hm hn A B hA hB
  have hs_pos : 0 < s := h1.1
  have hs_le_Smax : s ≤ Smax := le_trans
    (leastEigenvalue_le_of_eigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B) ⟨0, hm⟩)
    (eigenvalue_le_greatestEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B) ⟨0, hm⟩)
  have hSmax_pos : 0 < Smax := lt_of_lt_of_le hs_pos hs_le_Smax
  have hq_pos : 0 < q := by
    have h := h1.2.1
    nlinarith
  have hqQ : q ≤ Q := le_trans
    (leastEigenvalue_le_of_eigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) ⟨0, hm⟩)
    (eigenvalue_le_greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) ⟨0, hm⟩)
  have hQ_pos : 0 < Q := lt_of_lt_of_le hq_pos hqQ
  have hneg_eig := part1_neg_eig_enclosure m n hm hn A B hA hs_pos
  have hc_lt : c < 0 := by
    obtain ⟨y, hy1, _, hys⟩ := exists_unit_vec_leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
    let u := -(A⁻¹ *ᵥ (Bᵀ *ᵥ y))
    let z := Sum.elim u y
    have hzz : 0 < z ⬝ᵥ z := by
      rw [dotProduct_elim, hy1]
      have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun k _ => mul_self_nonneg _
      linarith
    have hzCz : z ⬝ᵥ (saddleMatrix A B *ᵥ z) = -s := by
      rw [saddle_mulVec_elim, dotProduct_elim]
      have hAu : A *ᵥ u = -(Bᵀ *ᵥ y) := by
        dsimp only [u]
        rw [mulVec_neg, mulVec_mulVec,
          mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec]
      have huAu : u ⬝ᵥ (A *ᵥ u) = s := by
        rw [hAu, dotProduct_neg]
        dsimp only [u]
        rw [neg_dotProduct, neg_neg, dotProduct_comm, ← schur_dotProduct_eq, hys]
      have hyBu : y ⬝ᵥ (B *ᵥ u) = -s := by
        dsimp only [u]
        rw [mulVec_neg, dotProduct_neg, mulVec_mulVec, mulVec_mulVec, hys]
      rw [dotProduct_add, huAu, u_dotProduct_transpose_mulVec, hyBu]
      ring
    have hc_le := leastEigenvalue_mul_dotProduct_le ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) z
    change c * (z ⬝ᵥ z) ≤ z ⬝ᵥ (saddleMatrix A B *ᵥ z) at hc_le
    rw [hzCz] at hc_le
    nlinarith [hs_pos, hzz]
  have hc_eig : ∃ i : Fin n ⊕ Fin m, (saddleHermitian hA B).eigenvalues i = c := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem
      (Finset.univ.image (saddleHermitian hA B).eigenvalues)
      (Finset.univ_nonempty_iff.mpr ⟨Sum.inl ⟨0, hn⟩⟩ |>.image _))
    exact ⟨i, hi⟩
  obtain ⟨ic, hic⟩ := hc_eig
  have hc_neg_bounds := hneg_eig ic (by rw [hic]; exact hc_lt)
  rw [hic] at hc_neg_bounds
  have hc_lb1 : (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2 ≤ c := hc_neg_bounds.1
  have hc_lb2 : (b - Real.sqrt (b ^ 2 + 4 * b * Smax)) / 2 ≤ c := hc_neg_bounds.2.2.1
  clear h1 hneg_eig hc_neg_bounds
  have hc_ub1 : c ≤ (b - Real.sqrt (b ^ 2 + 4 * Q)) / 2 := by
    obtain ⟨y, hy1, _, hyQ⟩ := exists_unit_vec_greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
    set r := (b - Real.sqrt (b ^ 2 + 4 * Q)) / 2
    have hr_neg : r < 0 := by
      have hsq : b < Real.sqrt (b ^ 2 + 4 * Q) :=
        Real.lt_sqrt_of_sq_lt (by linarith : b ^ 2 < b ^ 2 + 4 * Q)
      dsimp [r]
      linarith
    have hr_eq : r ^ 2 = b * r + Q := by
      have hsq : Real.sqrt (b ^ 2 + 4 * Q) ^ 2 = b ^ 2 + 4 * Q :=
        Real.sq_sqrt (by positivity)
      dsimp [r]
      nlinarith
    let t := r / Q
    let z := Sum.elim (t • (Bᵀ *ᵥ y)) y
    have hzz_pos : 0 < z ⬝ᵥ z := by
      rw [dotProduct_elim, hy1]
      have hnn : 0 ≤ (t • (Bᵀ *ᵥ y)) ⬝ᵥ (t • (Bᵀ *ᵥ y)) :=
        Finset.sum_nonneg fun k _ => mul_self_nonneg _
      linarith
    have hzz_eq : z ⬝ᵥ z = t ^ 2 * Q + 1 := by
      rw [dotProduct_elim, hy1, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← gram_dotProduct_eq, hyQ]
      ring
    have hzCz_le : z ⬝ᵥ (saddleMatrix A B *ᵥ z) ≤ r * (z ⬝ᵥ z) := by
      rw [saddle_mulVec_elim, dotProduct_elim, dotProduct_add]
      have h1 : (t • (Bᵀ *ᵥ y)) ⬝ᵥ (A *ᵥ (t • (Bᵀ *ᵥ y))) ≤ t ^ 2 * (b * Q) := by
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have hAb := dotProduct_mulVec_le_greatestEigenvalue_mul ⟨⟨0, hn⟩⟩ hA.isHermitian (Bᵀ *ᵥ y)
        rw [← gram_dotProduct_eq, hyQ] at hAb
        have : t * (t * ((Bᵀ *ᵥ y) ⬝ᵥ (A *ᵥ (Bᵀ *ᵥ y)))) ≤ t * (t * (b * Q)) := by
          nlinarith [mul_self_nonneg t]
        linarith
      have h2 : (t • (Bᵀ *ᵥ y)) ⬝ᵥ (Bᵀ *ᵥ y) = t * Q := by
        rw [smul_dotProduct, smul_eq_mul, ← gram_dotProduct_eq, hyQ]
      have h3 : y ⬝ᵥ (B *ᵥ (t • (Bᵀ *ᵥ y))) = t * Q := by
        rw [mulVec_smul, dotProduct_smul, smul_eq_mul, mulVec_mulVec, hyQ]
      rw [h2, h3, hzz_eq]
      have hid : t ^ 2 * (b * Q) + t * Q + t * Q = r * (t ^ 2 * Q + 1) := by
        dsimp [t]
        field_simp [hQ_pos.ne']
        nlinarith [hr_eq]
      linarith
    have hc_le := leastEigenvalue_mul_dotProduct_le ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) z
    change c * (z ⬝ᵥ z) ≤ z ⬝ᵥ (saddleMatrix A B *ᵥ z) at hc_le
    have hcz : c * (z ⬝ᵥ z) ≤ r * (z ⬝ᵥ z) := le_trans hc_le hzCz_le
    exact le_of_mul_le_mul_right hcz hzz_pos
  have hc_ub2 : c ≤ (a - Real.sqrt (a ^ 2 + 4 * a * Smax)) / 2 := by
    obtain ⟨y, hy1, _, hyS⟩ := exists_unit_vec_greatestEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
    set r := (a - Real.sqrt (a ^ 2 + 4 * a * Smax)) / 2
    have hr_neg : r < 0 := by
      have haS : 0 < a * Smax := mul_pos ha_pos hSmax_pos
      have hsq : a < Real.sqrt (a ^ 2 + 4 * a * Smax) :=
        Real.lt_sqrt_of_sq_lt (by linarith)
      dsimp [r]
      linarith
    have hr_eq : r ^ 2 = a * r + a * Smax := by
      have haS : 0 ≤ a * Smax := (mul_pos ha_pos hSmax_pos).le
      have hsq : Real.sqrt (a ^ 2 + 4 * a * Smax) ^ 2 = a ^ 2 + 4 * a * Smax :=
        Real.sq_sqrt (by nlinarith)
      dsimp [r]
      nlinarith
    let w := A⁻¹ *ᵥ (Bᵀ *ᵥ y)
    let t := r / Smax
    let z := Sum.elim (t • w) y
    have hzz_pos : 0 < z ⬝ᵥ z := by
      rw [dotProduct_elim, hy1]
      have hnn : 0 ≤ (t • w) ⬝ᵥ (t • w) := Finset.sum_nonneg fun k _ => mul_self_nonneg _
      linarith
    have hwAw : w ⬝ᵥ (A *ᵥ w) = Smax := by
      have hAw : A *ᵥ w = Bᵀ *ᵥ y := by
        dsimp only [w]
        rw [mulVec_mulVec, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
          one_mulVec]
      rw [hAw, dotProduct_comm, ← schur_dotProduct_eq, hyS]
    have hww_le : w ⬝ᵥ w ≤ Smax / a := by
      have h := leastEigenvalue_mul_dotProduct_le ⟨⟨0, hn⟩⟩ hA.isHermitian w
      rw [hwAw] at h
      rw [le_div_iff₀ ha_pos, mul_comm]
      exact h
    have hzz_le : z ⬝ᵥ z ≤ t ^ 2 * (Smax / a) + 1 := by
      rw [dotProduct_elim, hy1, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have h1 : t * (t * (w ⬝ᵥ w)) ≤ t * (t * (Smax / a)) := by
        nlinarith [mul_self_nonneg t, hww_le]
      linarith
    have hzCz_eq : z ⬝ᵥ (saddleMatrix A B *ᵥ z) = t ^ 2 * Smax + 2 * t * Smax := by
      rw [saddle_mulVec_elim, dotProduct_elim, dotProduct_add]
      have h1 : (t • w) ⬝ᵥ (A *ᵥ (t • w)) = t ^ 2 * Smax := by
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hwAw]
        ring
      have h2 : (t • w) ⬝ᵥ (Bᵀ *ᵥ y) = t * Smax := by
        rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, ← schur_dotProduct_eq, hyS]
      have h3 : y ⬝ᵥ (B *ᵥ (t • w)) = t * Smax := by
        dsimp only [w]
        rw [mulVec_smul, dotProduct_smul, smul_eq_mul, mulVec_mulVec, mulVec_mulVec, hyS]
      rw [h1, h2, h3]
      ring
    have hid : t ^ 2 * Smax + 2 * t * Smax = r * (t ^ 2 * (Smax / a) + 1) := by
      dsimp [t]
      field_simp [hSmax_pos.ne', ha_pos.ne']
      rw [hr_eq]
      ring
    have hr_le : r * (t ^ 2 * (Smax / a) + 1) ≤ r * (z ⬝ᵥ z) :=
      mul_le_mul_of_nonpos_left hzz_le hr_neg.le
    have hc_le := leastEigenvalue_mul_dotProduct_le ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) z
    change c * (z ⬝ᵥ z) ≤ z ⬝ᵥ (saddleMatrix A B *ᵥ z) at hc_le
    rw [hzCz_eq, hid] at hc_le
    have hcz : c * (z ⬝ᵥ z) ≤ r * (z ⬝ᵥ z) := le_trans hc_le hr_le
    exact le_of_mul_le_mul_right hcz hzz_pos
  exact ⟨hc_lb1, hc_ub1, hc_lb2, hc_ub2⟩

lemma part1_general_bounds :
    ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n), m ≤ n →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
        (hA : A.PosDef), B.rank = m →
      let a := leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
      let b := greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
      let s := leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
      let Smax := greatestEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
      let q := leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
      let Q := greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
      let c := leastEigenvalue ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B)
      (0 < s ∧ a * s ≤ q ∧ q ≤ b * s ∧ a * Smax ≤ Q ∧ Q ≤ b * Smax ∧
        ((q ≤ a ^ 2 ∨ (m = n ∧ Q ≤ a * b)) → s ≤ a)) ∧
      ((a - Real.sqrt (a ^ 2 + 4 * Q)) / 2 ≤ c ∧
        c ≤ (b - Real.sqrt (b ^ 2 + 4 * Q)) / 2 ∧
        (b - Real.sqrt (b ^ 2 + 4 * b * Smax)) / 2 ≤ c ∧
        c ≤ (a - Real.sqrt (a ^ 2 + 4 * a * Smax)) / 2) ∧
      (∀ i : Fin n ⊕ Fin m,
        let μ := (saddleHermitian hA B).eigenvalues i
        μ < 0 →
        (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2 ≤ μ ∧
        μ ≤ (b - Real.sqrt (b ^ 2 + 4 * q)) / 2 ∧
        (b - Real.sqrt (b ^ 2 + 4 * b * Smax)) / 2 ≤ μ ∧
        μ ≤ (a - Real.sqrt (a ^ 2 + 4 * a * s)) / 2 ∧
        -Smax < μ ∧
        (s ≤ a → μ ≤ ((1 - Real.sqrt 5) / 2) * s)) := by
  intro m n hm hn _hmn A B hA hB
  have h1 := part1_schur_gram_bounds m n hm hn A B hA hB
  have h2 := part1_neg_eig_enclosure m n hm hn A B hA h1.1
  have h3 := part1_saddle_bounds m n hm hn A B hA hB
  exact ⟨h1, h3, h2⟩

end Part1

section Part2

lemma diagonal_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal d).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial, eq_comm]
  split_ifs with h
  · simp [h]
  · rfl

lemma diagonal_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) : (Matrix.diagonal d).PosDef := by
  refine ⟨diagonal_isHermitian d, fun {x} hx => ?_⟩
  have hsum : (x.sum fun i xi => x.sum fun j xj => star xi * Matrix.diagonal d i j * xj) =
      x.sum fun i xi => d i * (xi * xi) := by
    simp only [Finsupp.sum, Matrix.diagonal_apply, star_trivial, mul_ite, mul_zero, ite_mul,
      zero_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.sum_ite_eq, hi, ↓reduceIte]
    ring
  rw [hsum]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  refine Finset.sum_pos' (fun j _ => mul_nonneg (hd j).le (mul_self_nonneg _))
    ⟨i, hi, mul_pos (hd i) (mul_self_pos.mpr (Finsupp.mem_support_iff.mp hi))⟩

lemma diagonal_leastEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Nonempty ι) (d : ι → ℝ) (α : ℝ)
    (hle : ∀ i, α ≤ d i) (hex : ∃ i, d i = α) :
    leastEigenvalue hι (diagonal_isHermitian d) = α := by
  apply le_antisymm
  · obtain ⟨i₀, hi₀⟩ := hex
    let x : ι → ℝ := Pi.single i₀ 1
    have hx1 : x ⬝ᵥ x = 1 := by
      simp [x, dotProduct, Pi.single_apply]
    have hxD : x ⬝ᵥ (Matrix.diagonal d *ᵥ x) = α := by
      simp [x, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, hi₀]
    have h := leastEigenvalue_mul_dotProduct_le hι (diagonal_isHermitian d) x
    rw [hx1, mul_one, hxD] at h
    exact h
  · obtain ⟨x, hx1, _, hxd⟩ := exists_unit_vec_leastEigenvalue hι (diagonal_isHermitian d)
    have h1 : α * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Matrix.diagonal d *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have : α * (x i * x i) ≤ d i * (x i * x i) :=
        mul_le_mul_of_nonneg_right (hle i) (mul_self_nonneg _)
      linarith
    rw [hx1, mul_one, hxd] at h1
    exact h1

lemma diagonal_greatestEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Nonempty ι) (d : ι → ℝ) (β : ℝ)
    (hle : ∀ i, d i ≤ β) (hex : ∃ i, d i = β) :
    greatestEigenvalue hι (diagonal_isHermitian d) = β := by
  apply le_antisymm
  · obtain ⟨x, hx1, _, hxd⟩ := exists_unit_vec_greatestEigenvalue hι (diagonal_isHermitian d)
    have h1 : x ⬝ᵥ (Matrix.diagonal d *ᵥ x) ≤ β * (x ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have : d i * (x i * x i) ≤ β * (x i * x i) :=
        mul_le_mul_of_nonneg_right (hle i) (mul_self_nonneg _)
      linarith
    rw [hx1, mul_one, hxd] at h1
    exact h1
  · obtain ⟨i₀, hi₀⟩ := hex
    let x : ι → ℝ := Pi.single i₀ 1
    have hx1 : x ⬝ᵥ x = 1 := by
      simp [x, dotProduct, Pi.single_apply]
    have hxD : x ⬝ᵥ (Matrix.diagonal d *ᵥ x) = β := by
      simp [x, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, hi₀]
    have h := dotProduct_mulVec_le_greatestEigenvalue_mul hι (diagonal_isHermitian d) x
    rw [hx1, mul_one, hxD] at h
    exact h

noncomputable def stdDiagB (m n : ℕ) (q Q : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if i.1 = j.1 then Real.sqrt (if i.1 = 0 then Q else q) else 0

lemma stdDiagB_mul_transpose (m n : ℕ) (hmn : m ≤ n) (q Q : ℝ) (hq : 0 ≤ q) (hQ : 0 ≤ Q) :
    stdDiagB m n q Q * (stdDiagB m n q Q)ᵀ =
      Matrix.diagonal (fun i : Fin m => if i.1 = 0 then Q else q) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, stdDiagB, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    let k₀ : Fin n := ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
    rw [Finset.sum_eq_single k₀]
    · simp only [k₀, ↓reduceIte]
      split_ifs <;> exact Real.mul_self_sqrt (by assumption)
    · intro k _ hk
      have hne : i.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro hk
      exact absurd (Finset.mem_univ k₀) hk
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i.1 = k.1
    · have hjk : j.1 ≠ k.1 := fun h => hij (Fin.ext (hik.trans h.symm))
      simp [hik, hjk]
    · simp [hik]

lemma stdDiagB_rank (m n : ℕ) (hmn : m ≤ n) (q Q : ℝ) (hq : 0 < q) (hQ : 0 < Q) :
    (stdDiagB m n q Q).rank = m := by
  refine rank_eq_of_transpose_mulVec_inj fun y₁ y₂ hy => ?_
  let y := y₁ - y₂
  have hy0 : (stdDiagB m n q Q)ᵀ *ᵥ y = 0 := by
    simp only [y, mulVec_sub, hy, sub_self]
  have hgram : y ⬝ᵥ ((stdDiagB m n q Q * (stdDiagB m n q Q)ᵀ) *ᵥ y) = 0 := by
    rw [gram_dotProduct_eq, hy0, dotProduct_zero]
  rw [stdDiagB_mul_transpose m n hmn q Q hq.le hQ.le] at hgram
  have hy_zero : ∀ i : Fin m, y i = 0 := by
    intro i
    have hsum : ∑ j : Fin m, (if j.1 = 0 then Q else q) * (y j) ^ 2 = 0 := by
      rw [← hgram]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hterm : (if i.1 = 0 then Q else q) * (y i) ^ 2 = 0 := by
      have hle : (if i.1 = 0 then Q else q) * (y i) ^ 2 ≤
          ∑ j : Fin m, (if j.1 = 0 then Q else q) * (y j) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin m => (if j.1 = 0 then Q else q) * (y j) ^ 2)
          (fun j _ => mul_nonneg (by split_ifs <;> linarith) (sq_nonneg _))
          (Finset.mem_univ i)
      have hge : 0 ≤ (if i.1 = 0 then Q else q) * (y i) ^ 2 :=
        mul_nonneg (by split_ifs <;> linarith) (sq_nonneg _)
      linarith
    have hpos : 0 < (if i.1 = 0 then Q else q) := by split_ifs <;> assumption
    rcases mul_eq_zero.mp hterm with h | h
    · linarith
    · exact sq_eq_zero_iff.mp h
  ext i
  exact sub_eq_zero.mp (hy_zero i)

lemma stdDiagB_gram_least (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (q Q : ℝ)
    (hq : 0 ≤ q) (hqQ : q ≤ Q) (hm1 : m = 1 → q = Q) :
    leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian (stdDiagB m n q Q)) = q := by
  have hgram : stdDiagB m n q Q * (stdDiagB m n q Q)ᵀ =
      Matrix.diagonal (fun i : Fin m => if i.1 = 0 then Q else q) :=
    stdDiagB_mul_transpose m n hmn q Q hq (le_trans hq hqQ)
  have heq : leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian (stdDiagB m n q Q)) =
      leastEigenvalue ⟨⟨0, hm⟩⟩ (diagonal_isHermitian (fun i : Fin m => if i.1 = 0 then Q else q)) := by
    congr 1
  rw [heq]
  apply diagonal_leastEigenvalue
  · intro i
    split_ifs
    · exact hqQ
    · exact le_refl q
  · by_cases hm_eq : m = 1
    · refine ⟨⟨0, hm⟩, ?_⟩
      simp [hm1 hm_eq]
    · have hm2 : 1 < m := by omega
      refine ⟨⟨1, hm2⟩, ?_⟩
      simp

lemma stdDiagB_gram_greatest (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (q Q : ℝ)
    (hq : 0 ≤ q) (hqQ : q ≤ Q) :
    greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian (stdDiagB m n q Q)) = Q := by
  have hgram : stdDiagB m n q Q * (stdDiagB m n q Q)ᵀ =
      Matrix.diagonal (fun i : Fin m => if i.1 = 0 then Q else q) :=
    stdDiagB_mul_transpose m n hmn q Q hq (le_trans hq hqQ)
  have heq : greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian (stdDiagB m n q Q)) =
      greatestEigenvalue ⟨⟨0, hm⟩⟩ (diagonal_isHermitian (fun i : Fin m => if i.1 = 0 then Q else q)) := by
    congr 1
  rw [heq]
  apply diagonal_greatestEigenvalue
  · intro i
    split_ifs
    · exact le_refl Q
    · exact hqQ
  · exact ⟨⟨0, hm⟩, by simp⟩

lemma inv_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · exact mul_inv_cancel₀ (hd i)
  · rfl

lemma stdDiagB_schur_eq (m n : ℕ) (hmn : m ≤ n) (q Q : ℝ) (hq : 0 ≤ q) (hQ : 0 ≤ Q)
    (d : Fin n → ℝ) (hd : ∀ j, 0 < d j) :
    stdDiagB m n q Q * (Matrix.diagonal d)⁻¹ * (stdDiagB m n q Q)ᵀ =
      Matrix.diagonal (fun i : Fin m => (if i.1 = 0 then Q else q) * (d ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)⁻¹) := by
  rw [inv_diagonal_eq d (fun j => (hd j).ne')]
  have hBMB : (stdDiagB m n q Q * Matrix.diagonal fun j => (d j)⁻¹) =
      Matrix.of (fun i k => stdDiagB m n q Q i k * (d k)⁻¹) := by
    ext i k
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hBMB]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, stdDiagB, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    let k₀ : Fin n := ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
    rw [Finset.sum_eq_single k₀]
    · simp only [k₀, ↓reduceIte]
      have hsq : Real.sqrt (if i.1 = 0 then Q else q) * Real.sqrt (if i.1 = 0 then Q else q) =
          if i.1 = 0 then Q else q := by
        split_ifs <;> exact Real.mul_self_sqrt (by assumption)
      calc Real.sqrt (if i.1 = 0 then Q else q) * (d k₀)⁻¹ * Real.sqrt (if i.1 = 0 then Q else q)
          = (Real.sqrt (if i.1 = 0 then Q else q) * Real.sqrt (if i.1 = 0 then Q else q)) * (d k₀)⁻¹ := by ring
      _ = (if i.1 = 0 then Q else q) * (d k₀)⁻¹ := by rw [hsq]
    · intro k _ hk
      have hne : i.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro hk
      exact absurd (Finset.mem_univ k₀) hk
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i.1 = k.1
    · have hjk : j.1 ≠ k.1 := fun h => hij (Fin.ext (hik.trans h.symm))
      simp [hik, hjk]
    · simp [hik]

lemma part2_sharpness_and_iff :
    ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n), m ≤ n →
      ∀ (a b q Q : ℝ), 0 < a → a ≤ b → (n = 1 → a = b) → 0 < q → q ≤ Q → (m = 1 → q = Q) →
      (∃ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (hA : A.PosDef),
        B.rank = m ∧
        leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = a ∧
        greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = b ∧
        leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = q ∧
        greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = Q ∧
        leastEigenvalue ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) =
          (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2) ∧
      ((∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (hA : A.PosDef),
          B.rank = m →
          leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = a →
          greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = b →
          leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = q →
          greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = Q →
          leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B) ≤
            leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian) ↔
        (q ≤ a ^ 2 ∨ (m = n ∧ Q ≤ a * b))) := by
  intro m n hm hn hmn a b q Q ha hab hn1 hq hqQ hm1
  have hQ : 0 < Q := lt_of_lt_of_le hq hqQ
  constructor
  · let dA : Fin n → ℝ := fun j => if j.1 = 0 then a else b
    let A := Matrix.diagonal dA
    have hdA_pos : ∀ j, 0 < dA j := fun j => by
      dsimp [dA]
      split_ifs <;> linarith
    have hA : A.PosDef := diagonal_posDef dA hdA_pos
    let B := stdDiagB m n q Q
    have hB : B.rank = m := stdDiagB_rank m n hmn q Q hq hQ
    have ha_eq : leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = a := by
      apply diagonal_leastEigenvalue
      · intro j
        dsimp [dA]
        split_ifs <;> linarith
      · exact ⟨⟨0, hn⟩, by simp [dA]⟩
    have hb_eq : greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = b := by
      apply diagonal_greatestEigenvalue
      · intro j
        dsimp [dA]
        split_ifs <;> linarith
      · by_cases hn_eq : n = 1
        · exact ⟨⟨0, hn⟩, by simp [dA, hn1 hn_eq]⟩
        · have hn2 : 1 < n := by omega
          exact ⟨⟨1, hn2⟩, by simp [dA]⟩
    have hq_eq : leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = q :=
      stdDiagB_gram_least m n hm hmn q Q hq.le hqQ hm1
    have hQ_eq : greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = Q :=
      stdDiagB_gram_greatest m n hm hmn q Q hq.le hqQ
    have hc_lb : (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2 ≤
        leastEigenvalue ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) := by
      have h := (part1_saddle_bounds m n hm hn A B hA hB).1
      rw [ha_eq, hQ_eq] at h
      exact h
    have hc_ub : leastEigenvalue ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) ≤
        (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2 := by
      set r := (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2
      have hr_eq : r ^ 2 = a * r + Q := by
        have hsq : Real.sqrt (a ^ 2 + 4 * Q) ^ 2 = a ^ 2 + 4 * Q := Real.sq_sqrt (by positivity)
        dsimp [r]
        nlinarith
      let u : Fin n → ℝ := Pi.single ⟨0, hn⟩ (r / Real.sqrt Q)
      let y : Fin m → ℝ := Pi.single ⟨0, hm⟩ 1
      let z := Sum.elim u y
      have hzz_eq : z ⬝ᵥ z = r ^ 2 / Q + 1 := by
        rw [dotProduct_elim]
        have huu : u ⬝ᵥ u = r ^ 2 / Q := by
          simp only [u, dotProduct, Pi.single_apply]
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp only [↓reduceIte]
            rw [div_mul_div_comm, Real.mul_self_sqrt hQ.le, sq]
          · intro j _ hj
            simp [hj]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        have hyy : y ⬝ᵥ y = 1 := by
          simp [y, dotProduct, Pi.single_apply]
        rw [huu, hyy]
      have hzz_pos : 0 < z ⬝ᵥ z := by
        rw [hzz_eq]
        positivity
      have hzCz_eq : z ⬝ᵥ (saddleMatrix A B *ᵥ z) = r * (z ⬝ᵥ z) := by
        rw [saddle_mulVec_elim, dotProduct_elim, dotProduct_add]
        have huAu : u ⬝ᵥ (A *ᵥ u) = a * (r ^ 2 / Q) := by
          simp only [u, A, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp only [↓reduceIte, dA]
            have hsqQ : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ.le
            field_simp [Real.sqrt_ne_zero'.mpr hQ]
            rw [hsqQ]
          · intro j _ hj
            simp [hj]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        have hyBu : y ⬝ᵥ (B *ᵥ u) = r := by
          have hBu0 : (B *ᵥ u) ⟨0, hm⟩ = r := by
            simp only [B, stdDiagB, mulVec, dotProduct, Matrix.of_apply, u, Pi.single_apply]
            rw [Finset.sum_eq_single ⟨0, hn⟩]
            · simp only [↓reduceIte]
              rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hQ)]
            · intro j _ hj
              simp [hj]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          simp only [y, dotProduct, Pi.single_apply]
          rw [Finset.sum_eq_single ⟨0, hm⟩]
          · simp [hBu0]
          · intro j _ hj
            simp [hj]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        have huBy : u ⬝ᵥ (Bᵀ *ᵥ y) = r := by
          rw [u_dotProduct_transpose_mulVec, hyBu]
        rw [huAu, huBy, hyBu, hzz_eq]
        field_simp [hQ.ne']
        nlinarith [hr_eq]
      have hc_le := leastEigenvalue_mul_dotProduct_le ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) z
      rw [hzCz_eq] at hc_le
      exact le_of_mul_le_mul_right hc_le hzz_pos
    exact ⟨A, B, hA, hB, ha_eq, hb_eq, hq_eq, hQ_eq, le_antisymm hc_ub hc_lb⟩
  · constructor
    · intro hall
      by_contra hneg
      push Not at hneg
      have hq_gt : a ^ 2 < q := hneg.1
      have hcase : m < n ∨ (m = n ∧ a * b < Q) := by
        by_cases hmn_eq : m = n
        · right
          exact ⟨hmn_eq, hneg.2 hmn_eq⟩
        · left
          omega
      rcases hcase with hmltn | ⟨hmn_eq, hQ_gt⟩
      · let dA : Fin n → ℝ := fun j => if j.1 < m then a else b
        let A := Matrix.diagonal dA
        have hdA_pos : ∀ j, 0 < dA j := fun j => by
          dsimp [dA]
          split_ifs <;> linarith
        have hA : A.PosDef := diagonal_posDef dA hdA_pos
        let B := stdDiagB m n q Q
        have hB : B.rank = m := stdDiagB_rank m n hmn q Q hq hQ
        have ha_eq : leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = a := by
          apply diagonal_leastEigenvalue
          · intro j
            dsimp [dA]
            split_ifs <;> linarith
          · exact ⟨⟨0, hm.trans hmltn⟩, by simp [dA, hm]⟩
        have hb_eq : greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = b := by
          apply diagonal_greatestEigenvalue
          · intro j
            dsimp [dA]
            split_ifs <;> linarith
          · exact ⟨⟨m, hmltn⟩, by simp [dA]⟩
        have hq_eq : leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = q :=
          stdDiagB_gram_least m n hm hmn q Q hq.le hqQ hm1
        have hQ_eq : greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = Q :=
          stdDiagB_gram_greatest m n hm hmn q Q hq.le hqQ
        have hs_le := hall A B hA hB ha_eq hb_eq hq_eq hQ_eq
        rw [ha_eq] at hs_le
        have hS_eq : B * A⁻¹ * Bᵀ =
            Matrix.diagonal (fun i : Fin m => (if i.1 = 0 then Q else q) * a⁻¹) := by
          have h1 := stdDiagB_schur_eq m n hmn q Q hq.le hQ.le dA hdA_pos
          convert h1 using 2
          ext i
          simp [dA, i.2]
        have hs_gt : a < leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B) := by
          obtain ⟨y, hy1, _, hys⟩ := exists_unit_vec_leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
          rw [← hys, hS_eq]
          have hlb : q * a⁻¹ * (y ⬝ᵥ y) ≤
              y ⬝ᵥ (Matrix.diagonal (fun i : Fin m => (if i.1 = 0 then Q else q) * a⁻¹) *ᵥ y) := by
            simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            have hcoeff : q * a⁻¹ ≤ (if i.1 = 0 then Q else q) * a⁻¹ := by
              apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr ha).le
              split_ifs <;> linarith
            have hmul : q * a⁻¹ * (y i * y i) ≤ (if i.1 = 0 then Q else q) * a⁻¹ * (y i * y i) :=
              mul_le_mul_of_nonneg_right hcoeff (mul_self_nonneg _)
            linarith
          rw [hy1, mul_one] at hlb
          have ha_lt_qa : a < q * a⁻¹ := by
            rw [lt_mul_inv_iff₀ ha]
            nlinarith
          exact lt_of_lt_of_le ha_lt_qa hlb
        linarith
      · let dA : Fin n → ℝ := fun j => if j.1 = 0 then b else a
        let A := Matrix.diagonal dA
        have hdA_pos : ∀ j, 0 < dA j := fun j => by
          dsimp [dA]
          split_ifs <;> linarith
        have hA : A.PosDef := diagonal_posDef dA hdA_pos
        let B := stdDiagB m n q Q
        have hB : B.rank = m := stdDiagB_rank m n hmn q Q hq hQ
        have ha_eq : leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = a := by
          apply diagonal_leastEigenvalue
          · intro j
            dsimp [dA]
            split_ifs <;> linarith
          · by_cases hn_eq : n = 1
            · exact ⟨⟨0, hn⟩, by simp [dA, hn1 hn_eq]⟩
            · have hn2 : 1 < n := by omega
              exact ⟨⟨1, hn2⟩, by simp [dA]⟩
        have hb_eq : greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = b := by
          apply diagonal_greatestEigenvalue
          · intro j
            dsimp [dA]
            split_ifs <;> linarith
          · exact ⟨⟨0, hn⟩, by simp [dA]⟩
        have hq_eq : leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = q :=
          stdDiagB_gram_least m n hm hmn q Q hq.le hqQ hm1
        have hQ_eq : greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = Q :=
          stdDiagB_gram_greatest m n hm hmn q Q hq.le hqQ
        have hs_le := hall A B hA hB ha_eq hb_eq hq_eq hQ_eq
        rw [ha_eq] at hs_le
        have hS_eq : B * A⁻¹ * Bᵀ =
            Matrix.diagonal (fun i : Fin m => if i.1 = 0 then Q * b⁻¹ else q * a⁻¹) := by
          have h1 := stdDiagB_schur_eq m n hmn q Q hq.le hQ.le dA hdA_pos
          convert h1 using 2
          ext i
          dsimp [dA]
          split_ifs <;> rfl
        have hs_gt : a < leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B) := by
          obtain ⟨y, hy1, _, hys⟩ := exists_unit_vec_leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
          rw [← hys, hS_eq]
          let m₀ := min (Q * b⁻¹) (q * a⁻¹)
          have hm₀ : a < m₀ := by
            refine lt_min ?_ ?_
            · rw [lt_mul_inv_iff₀ (lt_of_lt_of_le ha hab)]
              exact hQ_gt
            · rw [lt_mul_inv_iff₀ ha]
              nlinarith
          have hlb : m₀ * (y ⬝ᵥ y) ≤
              y ⬝ᵥ (Matrix.diagonal (fun i : Fin m => if i.1 = 0 then Q * b⁻¹ else q * a⁻¹) *ᵥ y) := by
            simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            have hcoeff : m₀ ≤ if i.1 = 0 then Q * b⁻¹ else q * a⁻¹ := by
              split_ifs
              · exact min_le_left _ _
              · exact min_le_right _ _
            have hmul : m₀ * (y i * y i) ≤
                (if i.1 = 0 then Q * b⁻¹ else q * a⁻¹) * (y i * y i) :=
              mul_le_mul_of_nonneg_right hcoeff (mul_self_nonneg _)
            linarith
          rw [hy1, mul_one] at hlb
          exact lt_of_lt_of_le hm₀ hlb
        linarith
    · intro hcond A B hA hB ha_eq hb_eq hq_eq hQ_eq
      have h := (part1_schur_gram_bounds m n hm hn A B hA hB).2.2.2.2.2
      rw [ha_eq, hb_eq, hq_eq, hQ_eq] at h
      rw [ha_eq]
      exact h hcond

end Part2

end OMA.S_mo_346449_c3.Proof

theorem OMA.solution : type_of% @OMA.S_mo_346449_c3.main :=
  ⟨OMA.S_mo_346449_c3.Proof.part1_general_bounds,
    OMA.S_mo_346449_c3.Proof.part2_sharpness_and_iff⟩
