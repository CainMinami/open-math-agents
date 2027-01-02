import OMAStatements.S_mo_251825_c2

open OMA.S_mo_251825_c2 Matrix

section Helpers

private noncomputable def Bmat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A.transpose * diagonal d * diagonal (fun i => (d i + a)⁻¹) * A

private noncomputable def Mmat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A.transpose * diagonal (fun i => (d i + a)⁻¹) * diagonal d * diagonal (fun i => (d i + a)⁻¹) * A

private noncomputable def Nmat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A.transpose * diagonal (fun i => d i * (d i + a)⁻¹ ^ 3) * A

private lemma Bmat_entry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) (a : ℝ)
    (j k : Fin n) :
    Bmat A d a j k = ∑ i : Fin m, A i j * (d i * (d i + a)⁻¹) * A i k := by
  simp only [Bmat, Matrix.mul_assoc, diagonal_mul_diagonal, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma Mmat_entry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) (a : ℝ)
    (j k : Fin n) :
    Mmat A d a j k = ∑ i : Fin m, A i j * (d i * (d i + a)⁻¹ ^ 2) * A i k := by
  simp only [Mmat, Matrix.mul_assoc, diagonal_mul_diagonal, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma Nmat_entry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) (a : ℝ)
    (j k : Fin n) :
    Nmat A d a j k = ∑ i : Fin m, A i j * (d i * (d i + a)⁻¹ ^ 3) * A i k := by
  simp only [Nmat, Matrix.mul_assoc, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma Bmat_symm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) (a : ℝ) :
    (Bmat A d a)ᵀ = Bmat A d a := by
  ext j k
  simp only [Matrix.transpose_apply, Bmat_entry]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma Mmat_symm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) (a : ℝ) :
    (Mmat A d a)ᵀ = Mmat A d a := by
  ext j k
  simp only [Matrix.transpose_apply, Mmat_entry]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma T_symm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) (a : ℝ) :
    (T A d a)ᵀ = T A d a := by
  change (Bmat A d a * (Mmat A d a)⁻¹ * Bmat A d a)ᵀ = Bmat A d a * (Mmat A d a)⁻¹ * Bmat A d a
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Bmat_symm, Matrix.transpose_nonsing_inv,
    Mmat_symm, Matrix.mul_assoc]

private lemma Mmat_quad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) (a : ℝ)
    (x : Fin n → ℝ) :
    dotProduct x (Mmat A d a *ᵥ x) = ∑ i : Fin m, d i * (d i + a)⁻¹ ^ 2 * (A *ᵥ x) i ^ 2 := by
  simp only [dotProduct, mulVec, Mmat_entry, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsq : (∑ k : Fin n, A i k * x k) ^ 2 = ∑ j : Fin n, ∑ k : Fin n, A i j * x j * (A i k * x k) := by
    rw [pow_two, Finset.sum_mul_sum]
  rw [hsq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma Bmat_quad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) (a : ℝ)
    (x : Fin n → ℝ) :
    dotProduct x (Bmat A d a *ᵥ x) = ∑ i : Fin m, d i * (d i + a)⁻¹ * (A *ᵥ x) i ^ 2 := by
  simp only [dotProduct, mulVec, Bmat_entry, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsq : (∑ k : Fin n, A i k * x k) ^ 2 = ∑ j : Fin n, ∑ k : Fin n, A i j * x j * (A i k * x k) := by
    rw [pow_two, Finset.sum_mul_sum]
  rw [hsq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma Nmat_quad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) (a : ℝ)
    (y : Fin n → ℝ) :
    dotProduct y (Nmat A d a *ᵥ y) = ∑ i : Fin m, d i * (d i + a)⁻¹ ^ 3 * (A *ᵥ y) i ^ 2 := by
  simp only [dotProduct, mulVec, Nmat_entry, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsq : (∑ k : Fin n, A i k * y k) ^ 2 = ∑ j : Fin n, ∑ k : Fin n, A i j * y j * (A i k * y k) := by
    rw [pow_two, Finset.sum_mul_sum]
  rw [hsq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma Mmat_bilin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) (a : ℝ)
    (x y : Fin n → ℝ) :
    dotProduct x (Mmat A d a *ᵥ y) = ∑ i : Fin m, d i * (d i + a)⁻¹ ^ 2 * (A *ᵥ x) i * (A *ᵥ y) i := by
  simp only [dotProduct, mulVec, Mmat_entry, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma Mmat_isUnit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : Aᵀ * A = 1)
    (d : Fin m → ℝ) (hd : ∀ i, 0 < d i) {a : ℝ} (ha : 0 < a) :
    IsUnit (Mmat A d a).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx_ne, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h0 : dotProduct x (Mmat A d a *ᵥ x) = 0 := by rw [hMx, dotProduct_zero]
  rw [Mmat_quad] at h0
  have hterm : ∀ i : Fin m, d i * (d i + a)⁻¹ ^ 2 * (A *ᵥ x) i ^ 2 = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
      have := hd j; positivity)).mp h0 i (Finset.mem_univ i)
  have hAx : A *ᵥ x = 0 := by
    ext i
    have hi := hterm i
    have hpos : 0 < d i * (d i + a)⁻¹ ^ 2 := by have := hd i; positivity
    have hsq : (A *ᵥ x) i ^ 2 = 0 := (mul_eq_zero.mp hi).resolve_left hpos.ne'
    exact sq_eq_zero_iff.mp hsq
  have hx0 : x = 0 := by
    calc x = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (Aᵀ * A) *ᵥ x := by rw [hA]
      _ = Aᵀ *ᵥ (A *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hAx, Matrix.mulVec_zero]
  exact hx_ne hx0

private lemma hasDerivAt_Bmat_entry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin m → ℝ) (hd : ∀ i, 0 < d i) {a : ℝ} (ha : 0 < a) (j k : Fin n) :
    HasDerivAt (fun t => Bmat A d t j k) ((-Mmat A d a) j k) a := by
  have h1 : (fun t => Bmat A d t j k) = fun t => ∑ i : Fin m, A i j * (d i * (d i + t)⁻¹) * A i k :=
    funext fun t => Bmat_entry A d t j k
  rw [h1]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => by
    have hne : d i + a ≠ 0 := by linarith [hd i]
    have hinv : HasDerivAt (fun t => (d i + t)⁻¹) (-((d i + a) ^ 2)⁻¹) a := by
      refine (((hasDerivAt_id a).const_add (d i)).inv hne).congr_deriv ?_
      dsimp only [id]; ring
    exact ((hinv.const_mul (d i)).const_mul (A i j)).mul_const (A i k))
  refine hsum.congr_deriv ?_
  rw [Matrix.neg_apply, Mmat_entry, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by rw [inv_pow]; ring

private lemma hasDerivAt_Mmat_entry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin m → ℝ) (hd : ∀ i, 0 < d i) {a : ℝ} (ha : 0 < a) (j k : Fin n) :
    HasDerivAt (fun t => Mmat A d t j k) ((-(2 : ℝ) • Nmat A d a) j k) a := by
  have h1 : (fun t => Mmat A d t j k) = fun t => ∑ i : Fin m, A i j * (d i * (d i + t)⁻¹ ^ 2) * A i k :=
    funext fun t => Mmat_entry A d t j k
  rw [h1]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => by
    have hne : d i + a ≠ 0 := by linarith [hd i]
    have hinv : HasDerivAt (fun t => (d i + t)⁻¹ ^ 2) (2 * (d i + a)⁻¹ ^ 1 * (-((d i + a) ^ 2)⁻¹)) a := by
      have h0 : HasDerivAt (fun t => (d i + t)⁻¹) (-((d i + a) ^ 2)⁻¹) a := by
        refine (((hasDerivAt_id a).const_add (d i)).inv hne).congr_deriv ?_
        dsimp only [id]; ring
      exact h0.pow 2
    exact ((hinv.const_mul (d i)).const_mul (A i j)).mul_const (A i k))
  refine hsum.congr_deriv ?_
  rw [Matrix.smul_apply, smul_eq_mul, Nmat_entry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [← inv_pow]; ring

private lemma hasDerivAt_matrix_mul_entry {n : ℕ} {P Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {P' Q' : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (hP : ∀ j k, HasDerivAt (fun t => P t j k) (P' j k) a)
    (hQ : ∀ j k, HasDerivAt (fun t => Q t j k) (Q' j k) a) (j k : Fin n) :
    HasDerivAt (fun t => (P t * Q t) j k) ((P' * Q a + P a * Q') j k) a := by
  have h1 : (fun t => (P t * Q t) j k) = fun t => ∑ r : Fin n, P t j r * Q t r k :=
    funext fun t => Matrix.mul_apply
  rw [h1]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun r _ => (hP j r).mul (hQ r k)
  refine hsum.congr_deriv ?_
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma hasDerivAt_matrix_inv_entry {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (hderiv : ∀ j k, HasDerivAt (fun t => M t j k) (M' j k) a)
    (hunit : IsUnit (M a).det) (j k : Fin n) :
    HasDerivAt (fun t => (M t)⁻¹ j k) ((-(M a)⁻¹ * M' * (M a)⁻¹) j k) a := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont_M : ContinuousAt M a :=
    continuousAt_pi.mpr fun r => continuousAt_pi.mpr fun s => (hderiv r s).continuousAt
  have hcont_inv_det : ContinuousAt Ring.inverse (M a).det := by
    have h := continuousAt_inv₀ (isUnit_iff_ne_zero.mp hunit)
    simpa [Ring.inverse_eq_inv'] using h
  have hcont_inv : ContinuousAt (fun t => (M t)⁻¹) a :=
    (continuousAt_matrix_inv (M a) hcont_inv_det).comp hcont_M
  have hdet_ne : ∀ᶠ t in nhdsWithin a {a}ᶜ, IsUnit (M t).det := by
    have hdet_cont : ContinuousAt (fun t => (M t).det) a :=
      (Continuous.matrix_det continuous_id).continuousAt.comp hcont_M
    exact Filter.Eventually.mono
      (nhdsWithin_le_nhds (hdet_cont.eventually_ne (isUnit_iff_ne_zero.mp hunit)))
      fun t ht => isUnit_iff_ne_zero.mpr ht
  have hev : ∀ᶠ t in nhdsWithin a {a}ᶜ,
      slope (fun s => (M s)⁻¹ j k) a t =
        -∑ r : Fin n, ∑ s : Fin n, (M t)⁻¹ j r * slope (fun u => M u r s) a t * (M a)⁻¹ s k := by
    filter_upwards [hdet_ne] with t ht
    have h1 : (M t)⁻¹ * M t = 1 := Matrix.nonsing_inv_mul (M t) ht
    have h2 : M a * (M a)⁻¹ = 1 := Matrix.mul_nonsing_inv (M a) hunit
    have hdiff : (M t)⁻¹ - (M a)⁻¹ = -((M t)⁻¹ * (M t - M a) * (M a)⁻¹) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
      abel
    have hentry := congrFun (congrFun hdiff j) k
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, slope_def_field] at hentry ⊢
    rw [hentry, neg_div, Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hlim : Filter.Tendsto
      (fun t => -∑ r : Fin n, ∑ s : Fin n, (M t)⁻¹ j r * slope (fun u => M u r s) a t * (M a)⁻¹ s k)
      (nhdsWithin a {a}ᶜ) (nhds ((-(M a)⁻¹ * M' * (M a)⁻¹) j k)) := by
    have hsum : Filter.Tendsto
        (fun t => ∑ r : Fin n, ∑ s : Fin n, (M t)⁻¹ j r * slope (fun u => M u r s) a t * (M a)⁻¹ s k)
        (nhdsWithin a {a}ᶜ) (nhds (∑ r : Fin n, ∑ s : Fin n, (M a)⁻¹ j r * M' r s * (M a)⁻¹ s k)) := by
      refine tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ => ?_
      have h1 : Filter.Tendsto (fun t => (M t)⁻¹ j r) (nhdsWithin a {a}ᶜ) (nhds ((M a)⁻¹ j r)) :=
        ((continuousAt_pi.mp (continuousAt_pi.mp hcont_inv j) r).tendsto).mono_left nhdsWithin_le_nhds
      have h2 : Filter.Tendsto (slope (fun u => M u r s) a) (nhdsWithin a {a}ᶜ) (nhds (M' r s)) :=
        hasDerivAt_iff_tendsto_slope.mp (hderiv r s)
      exact (h1.mul h2).mul tendsto_const_nhds
    convert hsum.neg using 1
    simp only [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, neg_mul, Finset.sum_neg_distrib,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  exact hlim.congr' (hev.mono fun _ h => h.symm)

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_251825_c2.main := by
  intro m n _ A hA d hd a b hb hab
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · show (T A d a - T A d b)ᴴ = T A d a - T A d b
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, T_symm, T_symm]
  · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    let φ : ℝ → ℝ := fun t => dotProduct x (T A d t *ᵥ x)
    change φ b ≤ φ a
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), ∃ D : ℝ, 0 ≤ D ∧ HasDerivAt φ D t := by
      intro t ht
      have hunit := Mmat_isUnit A hA d hd ht
      have hB := hasDerivAt_Bmat_entry A d hd ht
      have hM := hasDerivAt_Mmat_entry A d hd ht
      have hMinv := hasDerivAt_matrix_inv_entry hM hunit
      have hT : ∀ j k, HasDerivAt (fun s => T A d s j k)
          (((-Mmat A d t) * (Mmat A d t)⁻¹ * Bmat A d t +
            Bmat A d t * (-(Mmat A d t)⁻¹ * (-(2 : ℝ) • Nmat A d t) * (Mmat A d t)⁻¹) * Bmat A d t +
            Bmat A d t * (Mmat A d t)⁻¹ * (-Mmat A d t)) j k) t := by
        intro j k
        have hBM := hasDerivAt_matrix_mul_entry hB hMinv
        have hBMB := hasDerivAt_matrix_mul_entry hBM hB j k
        simpa [T, Bmat, Mmat, Matrix.add_mul, Matrix.mul_assoc] using hBMB
      have hMul1 : Mmat A d t * (Mmat A d t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
      have hMul2 : (Mmat A d t)⁻¹ * Mmat A d t = 1 := Matrix.nonsing_inv_mul _ hunit
      have hT' : (-Mmat A d t) * (Mmat A d t)⁻¹ * Bmat A d t +
            Bmat A d t * (-(Mmat A d t)⁻¹ * (-(2 : ℝ) • Nmat A d t) * (Mmat A d t)⁻¹) * Bmat A d t +
            Bmat A d t * (Mmat A d t)⁻¹ * (-Mmat A d t) =
          (2 : ℝ) • (Bmat A d t * (Mmat A d t)⁻¹ * Nmat A d t * (Mmat A d t)⁻¹ * Bmat A d t - Bmat A d t) := by
        rw [Matrix.neg_mul, hMul1, Matrix.neg_mul, Matrix.one_mul,
            Matrix.mul_neg, Matrix.mul_assoc (Bmat A d t) (Mmat A d t)⁻¹ (Mmat A d t),
            hMul2, Matrix.mul_one]
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.mul_assoc, smul_sub, neg_smul, two_smul]
        simp only [Matrix.add_mul, Matrix.mul_add]
        abel
      simp_rw [hT'] at hT
      have hφ : HasDerivAt φ
          (dotProduct x (((2 : ℝ) • (Bmat A d t * (Mmat A d t)⁻¹ * Nmat A d t * (Mmat A d t)⁻¹ * Bmat A d t - Bmat A d t)) *ᵥ x)) t := by
        have hrow : ∀ j : Fin n, HasDerivAt (fun s => (T A d s *ᵥ x) j)
            ((((2 : ℝ) • (Bmat A d t * (Mmat A d t)⁻¹ * Nmat A d t * (Mmat A d t)⁻¹ * Bmat A d t - Bmat A d t)) *ᵥ x) j) t := by
          intro j
          simp only [mulVec, dotProduct]
          exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hT j k).mul_const (x k)
        exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hrow j).const_mul (x j)
      refine ⟨_, ?_, hφ⟩
      let y : Fin n → ℝ := (Mmat A d t)⁻¹ *ᵥ (Bmat A d t *ᵥ x)
      have hMy : Mmat A d t *ᵥ y = Bmat A d t *ᵥ x := by
        simp only [y, Matrix.mulVec_mulVec]
        rw [← Matrix.mul_assoc, hMul1, Matrix.one_mul]
      have hval : dotProduct x (((2 : ℝ) • (Bmat A d t * (Mmat A d t)⁻¹ * Nmat A d t * (Mmat A d t)⁻¹ * Bmat A d t - Bmat A d t)) *ᵥ x) =
          2 * ∑ i : Fin m, d i * (d i + t)⁻¹ * ((d i + t)⁻¹ * (A *ᵥ y) i - (A *ᵥ x) i) ^ 2 := by
        have hterm1 : dotProduct x ((Bmat A d t * (Mmat A d t)⁻¹ * Nmat A d t * (Mmat A d t)⁻¹ * Bmat A d t) *ᵥ x) =
            dotProduct y (Nmat A d t *ᵥ y) := by
          have hsym : (Bmat A d t * (Mmat A d t)⁻¹)ᵀ = (Mmat A d t)⁻¹ * Bmat A d t := by
            rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Mmat_symm, Bmat_symm]
          calc dotProduct x ((Bmat A d t * (Mmat A d t)⁻¹ * Nmat A d t * (Mmat A d t)⁻¹ * Bmat A d t) *ᵥ x)
              = dotProduct x ((Bmat A d t * (Mmat A d t)⁻¹) *ᵥ (Nmat A d t *ᵥ y)) := by
                  simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = dotProduct ((Bmat A d t * (Mmat A d t)⁻¹)ᵀ *ᵥ x) (Nmat A d t *ᵥ y) := by
                  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            _ = dotProduct y (Nmat A d t *ᵥ y) := by
                  rw [hsym]; simp only [y, Matrix.mulVec_mulVec]
        have hterm2 : dotProduct x (Bmat A d t *ᵥ x) = dotProduct x (Mmat A d t *ᵥ y) := by
          rw [hMy]
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec,
            dotProduct_sub, hterm1]
        have hsum_eq : dotProduct y (Nmat A d t *ᵥ y) - dotProduct x (Bmat A d t *ᵥ x) =
            dotProduct y (Nmat A d t *ᵥ y) - 2 * dotProduct x (Mmat A d t *ᵥ y) + dotProduct x (Bmat A d t *ᵥ x) := by
          linarith [hterm2]
        rw [hsum_eq, Nmat_quad, Mmat_bilin, Bmat_quad]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hval]
      refine mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => ?_)
      have hdi := hd i
      have ht0 : 0 < t := ht
      positivity
    have hmono : MonotoneOn φ (Set.Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun t ht => (hderiv t ht).choose_spec.2.continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt)
        (fun t ht => by
          obtain ⟨D, hD, hdφ⟩ := hderiv t (interior_subset ht)
          rw [hdφ.deriv]; exact hD)
    exact hmono hb (lt_trans hb hab) hab.le
