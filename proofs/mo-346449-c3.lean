import OMAStatements.S_mo_346449_c3

/-!
Proof of OMA.S_mo_346449_c3.main for MathOverflow 346449.

Reuses the Hermitian Rayleigh-quotient bounds and inverse quadratic form bounds from
mo-346449-c2, extended to arbitrary finite index types so they apply uniformly to
A, B Bᵀ, S = B A⁻¹ Bᵀ, and the symmetric saddle point matrix C = [[A, Bᵀ], [B, 0]].
-/

namespace OMA.P_mo_346449_c3

open Matrix OMA.S_mo_346449_c3

section GeneralHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

private lemma attained_min (hι : Nonempty ι) (h : M.IsHermitian) :
    ∃ i, h.eigenvalues i = leastEigenvalue hι h := by
  have : Nonempty ι := hι
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image h.eigenvalues) (Finset.univ_nonempty.image _))
  exact ⟨i, hi⟩

private lemma attained_max (hι : Nonempty ι) (h : M.IsHermitian) :
    ∃ i, h.eigenvalues i = greatestEigenvalue hι h := by
  have : Nonempty ι := hι
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
    (Finset.max'_mem (Finset.univ.image h.eigenvalues) (Finset.univ_nonempty.image _))
  exact ⟨i, hi⟩

private lemma min_le_eigenvalue (hι : Nonempty ι) (h : M.IsHermitian) (i : ι) :
    leastEigenvalue hι h ≤ h.eigenvalues i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private lemma eigenvalue_le_max (hι : Nonempty ι) (h : M.IsHermitian) (i : ι) :
    h.eigenvalues i ≤ greatestEigenvalue hι h :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private lemma positive_min (hι : Nonempty ι) (h : M.PosDef) :
    0 < leastEigenvalue hι h.isHermitian := by
  obtain ⟨i, hi⟩ := attained_min hι h.isHermitian
  exact hi ▸ h.eigenvalues_pos i

private lemma positive_max (hι : Nonempty ι) (h : M.PosDef) :
    0 < greatestEigenvalue hι h.isHermitian := by
  obtain ⟨i, hi⟩ := attained_max hι h.isHermitian
  exact hi ▸ h.eigenvalues_pos i

private lemma eigenvector_dot_self (h : M.IsHermitian) (i : ι) :
    ⇑(h.eigenvectorBasis i) ⬝ᵥ ⇑(h.eigenvectorBasis i) = 1 := by
  have e := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (h.eigenvectorBasis i)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    h.eigenvectorBasis.orthonormal.1 i, RCLike.ofReal_one, one_pow] at e
  exact e

private lemma lower (hι : Nonempty ι) (h : M.IsHermitian) (x : ι → ℝ) :
    leastEigenvalue hι h * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  let a := leastEigenvalue hι h
  have H : (M - a • (1 : Matrix ι ι ℝ)).IsHermitian :=
    h.sub (isHermitian_one.smul (by exact star_trivial a))
  have P : (M - a • (1 : Matrix ι ι ℝ)).PosSemidef := by
    apply H.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    have hi : H.eigenvalues i + a ∈ spectrum ℝ M := by
      rw [spectrum.add_mem_iff, Algebra.algebraMap_eq_smul_one, add_comm, ← sub_eq_add_neg]
      exact H.eigenvalues_mem_spectrum_real i
    rw [h.spectrum_real_eq_range_eigenvalues] at hi
    obtain ⟨j, hj⟩ := hi
    have ha : a ≤ h.eigenvalues j := min_le_eigenvalue hι h j
    exact le_of_add_le_add_right (by rw [zero_add, ← hj]; exact ha : 0 + a ≤ H.eigenvalues i + a)
  have px := P.dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at px
  exact sub_nonneg.mp px

private lemma upper (hι : Nonempty ι) (h : M.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ greatestEigenvalue hι h * (x ⬝ᵥ x) := by
  let b := greatestEigenvalue hι h
  have H : (b • (1 : Matrix ι ι ℝ) - M).IsHermitian :=
    (isHermitian_one.smul (by exact star_trivial b)).sub h
  have P : (b • (1 : Matrix ι ι ℝ) - M).PosSemidef := by
    apply H.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    have hi : b - H.eigenvalues i ∈ spectrum ℝ M := by
      have ht := H.eigenvalues_mem_spectrum_real i
      rw [spectrum.mem_iff] at ht ⊢
      rw [map_sub, ← IsUnit.neg_iff, Algebra.algebraMap_eq_smul_one b]
      convert ht using 2
      abel
    rw [h.spectrum_real_eq_range_eigenvalues] at hi
    obtain ⟨j, hj⟩ := hi
    have hb : h.eigenvalues j ≤ b := eigenvalue_le_max hι h j
    rw [hj] at hb
    change (0 : ℝ) ≤ H.eigenvalues i
    exact (sub_le_sub_iff_left b).mp (by rw [sub_zero]; exact hb)
  have px := P.dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at px
  exact sub_nonneg.mp px

private lemma testMin (hι : Nonempty ι) (h : M.IsHermitian) (c : ℝ)
    (hc : ∀ x : ι → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)) :
    c ≤ leastEigenvalue hι h := by
  obtain ⟨i, hi⟩ := attained_min hι h
  have hv := hc ⇑(h.eigenvectorBasis i)
  rw [h.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, hi] at hv
  simpa only [eigenvector_dot_self h i, mul_one] using hv

private lemma testMax (hι : Nonempty ι) (h : M.IsHermitian) (c : ℝ)
    (hc : ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ c * (x ⬝ᵥ x)) :
    greatestEigenvalue hι h ≤ c := by
  obtain ⟨i, hi⟩ := attained_max hι h
  have hv := hc ⇑(h.eigenvectorBasis i)
  rw [h.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, hi] at hv
  simpa only [eigenvector_dot_self h i, mul_one] using hv

private lemma min_le_of_rayleigh (hι : Nonempty ι) (h : M.IsHermitian) (x : ι → ℝ)
    (hx : 0 < x ⬝ᵥ x) (r : ℝ) (hr : x ⬝ᵥ (M *ᵥ x) ≤ r * (x ⬝ᵥ x)) :
    leastEigenvalue hι h ≤ r := by
  have hlo := lower hι h x
  exact le_of_mul_le_mul_right (hlo.trans hr) hx

private lemma le_max_of_rayleigh (hι : Nonempty ι) (h : M.IsHermitian) (x : ι → ℝ)
    (hx : 0 < x ⬝ᵥ x) (r : ℝ) (hr : r * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)) :
    r ≤ greatestEigenvalue hι h := by
  have hhi := upper hι h x
  exact le_of_mul_le_mul_right (hr.trans hhi) hx

omit [DecidableEq ι] in
private lemma dotProduct_self_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

private lemma inverseBounds (hι : Nonempty ι) {A : Matrix ι ι ℝ} (h : A.PosDef) (u : ι → ℝ) :
    leastEigenvalue hι h.isHermitian * (u ⬝ᵥ (A⁻¹ *ᵥ u)) ≤ u ⬝ᵥ u ∧
    u ⬝ᵥ u ≤ greatestEigenvalue hι h.isHermitian * (u ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  let y := A⁻¹ *ᵥ u
  let a := leastEigenvalue hι h.isHermitian
  let b := greatestEigenvalue hι h.isHermitian
  have hy : A *ᵥ y = u := by
    rw [show y = A⁻¹ *ᵥ u from rfl, mulVec_mulVec,
      mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp h.isUnit), one_mulVec]
  have ha : 0 < a := positive_min hι h
  have hb : 0 < b := positive_max hι h
  change a * (u ⬝ᵥ y) ≤ u ⬝ᵥ u ∧ u ⬝ᵥ u ≤ b * (u ⬝ᵥ y)
  constructor
  · have hl : a * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A *ᵥ y) := lower hι h.isHermitian y
    rw [hy, dotProduct_comm y u] at hl
    have hs := (PosSemidef.one (n := ι) (R := ℝ)).dotProduct_mulVec_nonneg (u - a • y)
    rw [star_trivial, one_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      dotProduct_comm y u] at hs
    simp only [smul_eq_mul] at hs
    linarith only [hs, mul_le_mul_of_nonneg_left hl ha.le]
  · have hu : u ⬝ᵥ (A *ᵥ u) ≤ b * (u ⬝ᵥ u) := upper hι h.isHermitian u
    have ht : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
    have he : y ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ u := by
      rw [dotProduct_mulVec, ← mulVec_transpose, ht, hy]
    have hs := h.posSemidef.dotProduct_mulVec_nonneg (u - b • y)
    rw [star_trivial, mulVec_sub, mulVec_smul, hy, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      he, dotProduct_comm y u] at hs
    simp only [smul_eq_mul] at hs
    apply le_of_mul_le_mul_left _ hb
    change b * (u ⬝ᵥ u) ≤ b * (b * (u ⬝ᵥ y))
    linarith only [hu, hs]

end GeneralHermitian

section QuadraticHelpers

private lemma neg_root_lt_zero {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (p - Real.sqrt (p ^ 2 + 4 * q)) / 2 < 0 := by
  have hsq : Real.sqrt (p ^ 2 + 4 * q) ^ 2 = p ^ 2 + 4 * q := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt (p ^ 2 + 4 * q) := Real.sqrt_nonneg _
  nlinarith

private lemma neg_root_eq {p q : ℝ} (_hp : 0 ≤ p) (hq : 0 ≤ q) :
    let r := (p - Real.sqrt (p ^ 2 + 4 * q)) / 2
    r ^ 2 - p * r - q = 0 := by
  intro r
  have hsq : Real.sqrt (p ^ 2 + 4 * q) ^ 2 = p ^ 2 + 4 * q := Real.sq_sqrt (by positivity)
  have hr : 2 * r - p = -Real.sqrt (p ^ 2 + 4 * q) := by ring
  have h2 : (2 * r - p) ^ 2 = p ^ 2 + 4 * q := by rw [hr, neg_sq, hsq]
  linarith

private lemma quad_lower {p q μ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : μ ^ 2 - p * μ - q ≤ 0) :
    (p - Real.sqrt (p ^ 2 + 4 * q)) / 2 ≤ μ := by
  have hsq : Real.sqrt (p ^ 2 + 4 * q) ^ 2 = p ^ 2 + 4 * q := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt (p ^ 2 + 4 * q) := Real.sqrt_nonneg _
  nlinarith

private lemma quad_upper_neg {p q μ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hμ : μ < 0) (h : 0 ≤ μ ^ 2 - p * μ - q) :
    μ ≤ (p - Real.sqrt (p ^ 2 + 4 * q)) / 2 := by
  have hsq : Real.sqrt (p ^ 2 + 4 * q) ^ 2 = p ^ 2 + 4 * q := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt (p ^ 2 + 4 * q) := Real.sqrt_nonneg _
  nlinarith

private lemma axelsson_golden {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (hsa : s ≤ a) :
    (a - Real.sqrt (a ^ 2 + 4 * a * s)) / 2 ≤ ((1 - Real.sqrt 5) / 2) * s := by
  have hu : Real.sqrt (a ^ 2 + 4 * a * s) ^ 2 = a ^ 2 + 4 * a * s := Real.sq_sqrt (by positivity)
  have hv : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hunn : 0 ≤ Real.sqrt (a ^ 2 + 4 * a * s) := Real.sqrt_nonneg _
  have hvnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hv3 : Real.sqrt 5 < 3 := by nlinarith
  have hkey : (a - s + Real.sqrt 5 * s) ^ 2 ≤ Real.sqrt (a ^ 2 + 4 * a * s) ^ 2 := by
    rw [hu]
    have hdiff : (a ^ 2 + 4 * a * s) - (a - s + Real.sqrt 5 * s) ^ 2 =
        (6 - 2 * Real.sqrt 5) * s * (a - s) := by
      have : (a - s + Real.sqrt 5 * s) ^ 2 =
          a ^ 2 - 2 * a * s + s ^ 2 + 2 * Real.sqrt 5 * s * (a - s) + Real.sqrt 5 ^ 2 * s ^ 2 := by
        ring
      rw [this, hv]
      ring
    have hpos : 0 ≤ (6 - 2 * Real.sqrt 5) * s * (a - s) := by
      have h1 : 0 ≤ 6 - 2 * Real.sqrt 5 := by linarith
      have h2 : 0 ≤ a - s := sub_nonneg.mpr hsa
      positivity
    linarith
  have hle : a - s + Real.sqrt 5 * s ≤ Real.sqrt (a ^ 2 + 4 * a * s) := by nlinarith
  linarith

end QuadraticHelpers

section BlockHelpers

private lemma sum_dotProduct {m n : ℕ} (u v : Fin n ⊕ Fin m → ℝ) :
    u ⬝ᵥ v = (u ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) + (u ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr) := by
  simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply]

private lemma saddle_mulVec_inl {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (z : Fin n ⊕ Fin m → ℝ) :
    (saddleMatrix A B *ᵥ z) ∘ Sum.inl = A *ᵥ (z ∘ Sum.inl) + Bᵀ *ᵥ (z ∘ Sum.inr) := by
  ext i
  simp [saddleMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]

private lemma saddle_mulVec_inr {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (z : Fin n ⊕ Fin m → ℝ) :
    (saddleMatrix A B *ᵥ z) ∘ Sum.inr = B *ᵥ (z ∘ Sum.inl) := by
  ext j
  simp [saddleMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]

private lemma dotProduct_transpose_mulVec {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    x ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]

private lemma saddle_quad {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (z : Fin n ⊕ Fin m → ℝ) :
    z ⬝ᵥ (saddleMatrix A B *ᵥ z) =
      (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) +
        2 * ((z ∘ Sum.inr) ⬝ᵥ (B *ᵥ (z ∘ Sum.inl))) := by
  rw [sum_dotProduct, saddle_mulVec_inl, saddle_mulVec_inr, dotProduct_add,
    dotProduct_transpose_mulVec]
  ring

private lemma saddle_quad_elim {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    Sum.elim x y ⬝ᵥ (saddleMatrix A B *ᵥ Sum.elim x y) =
      x ⬝ᵥ (A *ᵥ x) + 2 * (y ⬝ᵥ (B *ᵥ x)) := by
  simpa [Function.comp_def] using saddle_quad A B (Sum.elim x y)

private lemma elim_dotProduct_elim {m n : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    Sum.elim x y ⬝ᵥ Sum.elim x y = x ⬝ᵥ x + y ⬝ᵥ y := by
  simp

end BlockHelpers

section UniversalBounds

private lemma vecMul_injective_of_rank {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hr : B.rank = m) : Function.Injective B.vecMul := by
  rw [vecMul_injective_iff, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin,
    Set.finrank, ← rank_eq_finrank_span_row]
  exact hr.symm

private lemma gram_posDef {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ} (hr : B.rank = m) :
    (B * Bᵀ).PosDef := by
  have inj := vecMul_injective_of_rank hr
  have h1 : (B * (1 : Matrix (Fin n) (Fin n) ℝ) * Bᴴ).PosDef :=
    (PosDef.one (n := Fin n) (R := ℝ)).mul_mul_conjTranspose_same inj
  simpa only [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial] using h1

private lemma schur_posDef {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {B : Matrix (Fin m) (Fin n) ℝ} (hr : B.rank = m) :
    (B * A⁻¹ * Bᵀ).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hA.inv.mul_mul_conjTranspose_same (B := B) (vecMul_injective_of_rank hr)

private lemma square_schur_upper {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (heq : m = n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.PosDef) (hr : B.rank = m) :
    greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian *
        leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B) ≤
      greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) := by
  subst heq
  let b := greatestEigenvalue ⟨⟨0, hm⟩⟩ hA.isHermitian
  let s := leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
  let Q := greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
  have hb : 0 < b := positive_max ⟨⟨0, hm⟩⟩ hA
  obtain ⟨i, hi⟩ := attained_max ⟨⟨0, hm⟩⟩ hA.isHermitian
  let v : Fin m → ℝ := ⇑(hA.isHermitian.eigenvectorBasis i)
  have hv_eig : A *ᵥ v = b • v := by
    simpa [v, hi] using hA.isHermitian.mulVec_eigenvectorBasis i
  have hv_norm : v ⬝ᵥ v = 1 := eigenvector_dot_self hA.isHermitian i
  have hinj : Function.Injective Bᵀ.mulVecLin := by
    intro y₁ y₂ hy
    have hvec : y₁ ᵥ* B = y₂ ᵥ* B := by
      simpa [mulVecLin_apply, mulVec_transpose] using hy
    exact vecMul_injective_of_rank hr hvec
  have hsurj : Function.Surjective Bᵀ.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨y, hy⟩ := hsurj v
  have hBy : Bᵀ *ᵥ y = v := by simpa only [mulVecLin_apply] using hy
  have hAinv_v : A⁻¹ *ᵥ v = b⁻¹ • v := by
    have h1 : A *ᵥ (b⁻¹ • v) = v := by
      rw [mulVec_smul, hv_eig, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
    calc
      A⁻¹ *ᵥ v = A⁻¹ *ᵥ (A *ᵥ (b⁻¹ • v)) := by rw [h1]
      _ = (A⁻¹ * A) *ᵥ (b⁻¹ • v) := by rw [mulVec_mulVec]
      _ = b⁻¹ • v := by
        rw [nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hy_pos : 0 < y ⬝ᵥ y := by
    have hG := upper ⟨⟨0, hm⟩⟩ (gramHermitian B) y
    have hGq : y ⬝ᵥ ((B * Bᵀ) *ᵥ y) = 1 := by
      rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, hBy, hv_norm]
    have hQ : 0 < Q := positive_max ⟨⟨0, hm⟩⟩ (gram_posDef hr)
    nlinarith
  have hs_le : s * (y ⬝ᵥ y) ≤ b⁻¹ := by
    have hlo := lower ⟨⟨0, hm⟩⟩ (schurHermitian hA B) y
    have hSy : y ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ y) = b⁻¹ := by
      rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← dotProduct_transpose_mulVec,
        hBy, hAinv_v, smul_dotProduct, smul_eq_mul, hv_norm, mul_one]
    linarith
  have hQ_ge : 1 ≤ Q * (y ⬝ᵥ y) := by
    have hhi := upper ⟨⟨0, hm⟩⟩ (gramHermitian B) y
    have hGq : y ⬝ᵥ ((B * Bᵀ) *ᵥ y) = 1 := by
      rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, hBy, hv_norm]
    linarith
  have h1 : b * s * (y ⬝ᵥ y) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hs_le hb.le
    rw [mul_inv_cancel₀ hb.ne'] at hmul
    linarith
  exact le_of_mul_le_mul_right (h1.trans hQ_ge) hy_pos

private lemma saddle_lower_Q {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.PosDef) (hr : B.rank = m) :
    let a := leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
    let Q := greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
    (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2 ≤
      leastEigenvalue ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) := by
  intro a Q
  have ha : 0 < a := positive_min ⟨⟨0, hn⟩⟩ hA
  have hQ : 0 < Q := positive_max ⟨⟨0, hm⟩⟩ (gram_posDef hr)
  let r := (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2
  have hr_neg : r < 0 := neg_root_lt_zero ha hQ
  have hr_eq : r ^ 2 - a * r - Q = 0 := neg_root_eq ha.le hQ.le
  have har : 0 < a - r := by linarith
  apply testMin ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) r
  intro z
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  let u := Bᵀ *ᵥ y
  rw [sum_dotProduct, saddle_quad]
  change r * (x ⬝ᵥ x + y ⬝ᵥ y) ≤ x ⬝ᵥ (A *ᵥ x) + 2 * (y ⬝ᵥ (B *ᵥ x))
  have hAx : a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := lower ⟨⟨0, hn⟩⟩ hA.isHermitian x
  have hu_le : u ⬝ᵥ u ≤ Q * (y ⬝ᵥ y) := by
    have hhi := upper ⟨⟨0, hm⟩⟩ (gramHermitian B) y
    have hEq : y ⬝ᵥ ((B * Bᵀ) *ᵥ y) = u ⬝ᵥ u := by
      rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec]
    linarith
  have hsq : 0 ≤ ((a - r) • x + u) ⬝ᵥ ((a - r) • x + u) := dotProduct_self_nonneg _
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, dotProduct_comm u x, dotProduct_transpose_mulVec] at hsq
  simp only [smul_eq_mul] at hsq
  have hkey : 0 ≤ (a - r) * (x ⬝ᵥ (A *ᵥ x) + 2 * (y ⬝ᵥ (B *ᵥ x)) - r * (x ⬝ᵥ x + y ⬝ᵥ y)) := by
    have h1 : (a - r) * (a * (x ⬝ᵥ x)) ≤ (a - r) * (x ⬝ᵥ (A *ᵥ x)) :=
      mul_le_mul_of_nonneg_left hAx har.le
    have h2 : (a - r) * (-r) * (y ⬝ᵥ y) = Q * (y ⬝ᵥ y) := by
      have : (a - r) * (-r) = Q := by linarith only [hr_eq]
      rw [this]
    linarith only [h1, h2, hu_le, hsq]
  nlinarith

private lemma saddle_upper_Q {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.PosDef) (hr : B.rank = m) :
    let b := greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
    let Q := greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
    leastEigenvalue ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) ≤
      (b - Real.sqrt (b ^ 2 + 4 * Q)) / 2 := by
  intro b Q
  have hb : 0 < b := positive_max ⟨⟨0, hn⟩⟩ hA
  have hQ : 0 < Q := positive_max ⟨⟨0, hm⟩⟩ (gram_posDef hr)
  let r := (b - Real.sqrt (b ^ 2 + 4 * Q)) / 2
  have hr_eq : r ^ 2 - b * r - Q = 0 := neg_root_eq hb.le hQ.le
  obtain ⟨i, hi⟩ := attained_max ⟨⟨0, hm⟩⟩ (gramHermitian B)
  let y : Fin m → ℝ := ⇑((gramHermitian B).eigenvectorBasis i)
  have hy_norm : y ⬝ᵥ y = 1 := eigenvector_dot_self (gramHermitian B) i
  have hGy : y ⬝ᵥ ((B * Bᵀ) *ᵥ y) = Q := by
    have he := (gramHermitian B).mulVec_eigenvectorBasis i
    change (B * Bᵀ) *ᵥ y = ((gramHermitian B).eigenvalues i) • y at he
    rw [he, dotProduct_smul, smul_eq_mul, hi, hy_norm, mul_one]
  let u : Fin n → ℝ := Bᵀ *ᵥ y
  have hu_norm : u ⬝ᵥ u = Q := by
    rw [show u = Bᵀ *ᵥ y from rfl, dotProduct_transpose_mulVec, mulVec_mulVec]
    exact hGy
  have hyBu : y ⬝ᵥ (B *ᵥ u) = Q := by
    rw [← dotProduct_transpose_mulVec]
    exact hu_norm
  let t : ℝ := r / Q
  let z : Fin n ⊕ Fin m → ℝ := Sum.elim (t • u) y
  have hz_norm : z ⬝ᵥ z = t ^ 2 * Q + 1 := by
    rw [elim_dotProduct_elim, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hu_norm, hy_norm]
    ring
  have hz_pos : 0 < z ⬝ᵥ z := by rw [hz_norm]; positivity
  apply min_le_of_rayleigh ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) z hz_pos r
  rw [saddle_quad_elim, mulVec_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hyBu, hz_norm]
  have huA : u ⬝ᵥ (A *ᵥ u) ≤ b * Q := by
    simpa [hu_norm] using upper ⟨⟨0, hn⟩⟩ hA.isHermitian u
  have hcomb : t * (t * (u ⬝ᵥ (A *ᵥ u))) + 2 * (t * Q) ≤ (b * t ^ 2 + 2 * t) * Q := by
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  have halg : (b * t ^ 2 + 2 * t) * Q = r * (t ^ 2 * Q + 1) := by
    have hQne : Q ≠ 0 := hQ.ne'
    dsimp only [t]
    field_simp
    nlinarith [hr_eq]
  linarith

private lemma saddle_upper_Smax {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.PosDef) (hr : B.rank = m) :
    let a := leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
    let Smax := greatestEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
    leastEigenvalue ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) ≤
      (a - Real.sqrt (a ^ 2 + 4 * a * Smax)) / 2 := by
  intro a Smax
  have ha : 0 < a := positive_min ⟨⟨0, hn⟩⟩ hA
  have hS : 0 < Smax := positive_max ⟨⟨0, hm⟩⟩ (schur_posDef hA hr)
  let r := (a - Real.sqrt (a ^ 2 + 4 * a * Smax)) / 2
  have hr_neg : r < 0 := by
    have := neg_root_lt_zero ha (mul_pos ha hS)
    simpa [r, mul_assoc] using this
  have hr_eq : r ^ 2 - a * r - a * Smax = 0 := by
    have := neg_root_eq ha.le (mul_pos ha hS).le
    simpa [r, mul_assoc] using this
  obtain ⟨i, hi⟩ := attained_max ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
  let y : Fin m → ℝ := ⇑((schurHermitian hA B).eigenvectorBasis i)
  have hy_norm : y ⬝ᵥ y = 1 := eigenvector_dot_self (schurHermitian hA B) i
  have hSy : y ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ y) = Smax := by
    have he := (schurHermitian hA B).mulVec_eigenvectorBasis i
    change (B * A⁻¹ * Bᵀ) *ᵥ y = ((schurHermitian hA B).eigenvalues i) • y at he
    rw [he, dotProduct_smul, smul_eq_mul, hi, hy_norm, mul_one]
  let w : Fin n → ℝ := A⁻¹ *ᵥ (Bᵀ *ᵥ y)
  have hAw : A *ᵥ w = Bᵀ *ᵥ y := by
    rw [show w = A⁻¹ *ᵥ (Bᵀ *ᵥ y) from rfl, mulVec_mulVec,
      mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hyBw : y ⬝ᵥ (B *ᵥ w) = Smax := by
    rw [show w = A⁻¹ *ᵥ (Bᵀ *ᵥ y) from rfl, mulVec_mulVec, mulVec_mulVec]
    exact hSy
  have hwAw : w ⬝ᵥ (A *ᵥ w) = Smax := by
    rw [hAw, dotProduct_transpose_mulVec]
    exact hyBw
  have hw_le : a * (w ⬝ᵥ w) ≤ Smax := by
    simpa [hwAw] using lower ⟨⟨0, hn⟩⟩ hA.isHermitian w
  let t : ℝ := r / Smax
  let z : Fin n ⊕ Fin m → ℝ := Sum.elim (t • w) y
  have hz_norm : z ⬝ᵥ z = t ^ 2 * (w ⬝ᵥ w) + 1 := by
    rw [elim_dotProduct_elim, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hy_norm]
    ring
  have hz_pos : 0 < z ⬝ᵥ z := by
    rw [hz_norm]
    have hwnn : 0 ≤ w ⬝ᵥ w := dotProduct_self_nonneg w
    nlinarith [sq_nonneg t]
  apply min_le_of_rayleigh ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) z hz_pos r
  rw [saddle_quad_elim, mulVec_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hwAw, hyBw, hz_norm]
  have hnorm_upper : t ^ 2 * (w ⬝ᵥ w) + 1 ≤ t ^ 2 * (Smax / a) + 1 := by
    have hwa : w ⬝ᵥ w ≤ Smax / a := (le_div_iff₀ ha).mpr (by linarith)
    nlinarith [sq_nonneg t]
  have halg : t * (t * Smax) + 2 * (t * Smax) = r * (t ^ 2 * (Smax / a) + 1) := by
    have hSne : Smax ≠ 0 := hS.ne'
    have hane : a ≠ 0 := ha.ne'
    dsimp only [t]
    field_simp
    nlinarith [hr_eq]
  nlinarith

private lemma saddle_neg_eig_bounds {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.PosDef) (hr : B.rank = m) (i : Fin n ⊕ Fin m) :
    let a := leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
    let b := greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
    let s := leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
    let Smax := greatestEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
    let q := leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
    let Q := greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
    let μ := (saddleHermitian hA B).eigenvalues i
    μ < 0 →
      (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2 ≤ μ ∧
      μ ≤ (b - Real.sqrt (b ^ 2 + 4 * q)) / 2 ∧
      (b - Real.sqrt (b ^ 2 + 4 * b * Smax)) / 2 ≤ μ ∧
      μ ≤ (a - Real.sqrt (a ^ 2 + 4 * a * s)) / 2 ∧
      -Smax < μ ∧
      (s ≤ a → μ ≤ ((1 - Real.sqrt 5) / 2) * s) := by
  intro a b s Smax q Q μ hμ
  have ha : 0 < a := positive_min ⟨⟨0, hn⟩⟩ hA
  have hb : 0 < b := positive_max ⟨⟨0, hn⟩⟩ hA
  have hs : 0 < s := positive_min ⟨⟨0, hm⟩⟩ (schur_posDef hA hr)
  have hS : 0 < Smax := positive_max ⟨⟨0, hm⟩⟩ (schur_posDef hA hr)
  have hq : 0 < q := positive_min ⟨⟨0, hm⟩⟩ (gram_posDef hr)
  let z : Fin n ⊕ Fin m → ℝ := ⇑((saddleHermitian hA B).eigenvectorBasis i)
  have hz_eig : saddleMatrix A B *ᵥ z = μ • z := (saddleHermitian hA B).mulVec_eigenvectorBasis i
  have hz_norm : z ⬝ᵥ z = 1 := eigenvector_dot_self (saddleHermitian hA B) i
  let x : Fin n → ℝ := z ∘ Sum.inl
  let y : Fin m → ℝ := z ∘ Sum.inr
  have hnorm_split : x ⬝ᵥ x + y ⬝ᵥ y = 1 := by
    rw [← sum_dotProduct]; exact hz_norm
  have htop : A *ᵥ x + Bᵀ *ᵥ y = μ • x := by
    calc
      A *ᵥ x + Bᵀ *ᵥ y = (saddleMatrix A B *ᵥ z) ∘ Sum.inl := (saddle_mulVec_inl A B z).symm
      _ = (μ • z) ∘ Sum.inl := by rw [hz_eig]
      _ = μ • x := rfl
  have hbot : B *ᵥ x = μ • y := by
    calc
      B *ᵥ x = (saddleMatrix A B *ᵥ z) ∘ Sum.inr := (saddle_mulVec_inr A B z).symm
      _ = (μ • z) ∘ Sum.inr := by rw [hz_eig]
      _ = μ • y := rfl
  have hxBy : x ⬝ᵥ (Bᵀ *ᵥ y) = μ * (y ⬝ᵥ y) := by
    rw [dotProduct_transpose_mulVec, hbot, dotProduct_smul, smul_eq_mul]
  have hxAx : x ⬝ᵥ (A *ᵥ x) - μ * (x ⬝ᵥ x) = (-μ) * (y ⬝ᵥ y) := by
    have hdot := congrArg (fun v => x ⬝ᵥ v) htop
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hxBy] at hdot
    linarith
  have hy_pos : 0 < y ⬝ᵥ y := by
    have hxx_nn : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg x
    have hyy_nn : 0 ≤ y ⬝ᵥ y := dotProduct_self_nonneg y
    have hAx_nn : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
      simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x
    nlinarith
  -- 1. Lower bound from (a, Q)
  have h_lo_Q : (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2 ≤ μ :=
    (saddle_lower_Q hm hn hA hr).trans (min_le_eigenvalue ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) i)
  -- 2. Upper bound from (b, q)
  have h_hi_q : μ ≤ (b - Real.sqrt (b ^ 2 + 4 * q)) / 2 := by
    let u : Fin n → ℝ := Bᵀ *ᵥ y
    have hMx : A *ᵥ x - μ • x = -u := by
      ext k
      have hk := congrFun htop k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, u] at hk ⊢
      linarith
    have hAt : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    let v : Fin n → ℝ := u + (b - μ) • x
    have hv_nn : 0 ≤ v ⬝ᵥ (A *ᵥ v) - μ * (v ⬝ᵥ v) := by
      have h1 : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
        simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg v
      have h2 : 0 ≤ v ⬝ᵥ v := dotProduct_self_nonneg v
      nlinarith
    have hAv : A *ᵥ v - μ • v = (A *ᵥ u - μ • u) - (b - μ) • u := by
      ext k
      have hk := congrFun hMx k
      simp only [v, mulVec_add, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.neg_apply, smul_eq_mul] at hk ⊢
      nlinarith
    have hv_expand : v ⬝ᵥ (A *ᵥ v) - μ * (v ⬝ᵥ v) = v ⬝ᵥ (A *ᵥ v - μ • v) := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hxMu : x ⬝ᵥ (A *ᵥ u - μ • u) = -(u ⬝ᵥ u) := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
        ← mulVec_transpose, hAt]
      have : (A *ᵥ x) ⬝ᵥ u - μ * (x ⬝ᵥ u) = (A *ᵥ x - μ • x) ⬝ᵥ u := by
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [this, hMx, neg_dotProduct]
    have huMu : u ⬝ᵥ (A *ᵥ u - μ • u) ≤ (b - μ) * (u ⬝ᵥ u) := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hhi := upper ⟨⟨0, hn⟩⟩ hA.isHermitian u
      linarith
    rw [hv_expand, hAv] at hv_nn
    have hv_step : v ⬝ᵥ ((A *ᵥ u - μ • u) - (b - μ) • u) =
        u ⬝ᵥ (A *ᵥ u - μ • u) - (b - μ) * (u ⬝ᵥ u) +
          (b - μ) * (x ⬝ᵥ (A *ᵥ u - μ • u) - (b - μ) * (x ⬝ᵥ u)) := by
      simp only [v, add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hv_step, hxMu, hxBy] at hv_nn
    have huu_le : u ⬝ᵥ u ≤ (b - μ) * (-μ) * (y ⬝ᵥ y) := by
      have hbm : 0 < b - μ := by linarith only [hb, hμ]
      have hmul : (b - μ) * (u ⬝ᵥ u) ≤ (b - μ) * ((b - μ) * (-μ) * (y ⬝ᵥ y)) := by
        linarith only [hv_nn, huMu]
      exact le_of_mul_le_mul_left hmul hbm
    have hq_le : q * (y ⬝ᵥ y) ≤ u ⬝ᵥ u := by
      have hlo := lower ⟨⟨0, hm⟩⟩ (gramHermitian B) y
      have hEq : y ⬝ᵥ ((B * Bᵀ) *ᵥ y) = u ⬝ᵥ u := by
        rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec]
      linarith only [hlo, hEq]
    have hquad : 0 ≤ μ ^ 2 - b * μ - q := by
      have hdiv : q ≤ (b - μ) * (-μ) := le_of_mul_le_mul_right (hq_le.trans huu_le) hy_pos
      linarith only [hdiv]
    exact quad_upper_neg hb hq hμ hquad
  -- 3. Schur identity: yᵀ S y + μ (y ⬝ᵥ y) = μ^2 (xᵀ A⁻¹ x) - μ (x ⬝ᵥ x)
  have hS_id : y ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ y) + μ * (y ⬝ᵥ y) =
      μ ^ 2 * (x ⬝ᵥ (A⁻¹ *ᵥ x)) - μ * (x ⬝ᵥ x) := by
    let w : Fin n → ℝ := A⁻¹ *ᵥ (Bᵀ *ᵥ y)
    have hAw : A *ᵥ w = Bᵀ *ᵥ y := by
      rw [show w = A⁻¹ *ᵥ (Bᵀ *ᵥ y) from rfl, mulVec_mulVec,
        mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
    have hAxw : A *ᵥ (x + w) = μ • x := by
      rw [mulVec_add, hAw]; exact htop
    have hxw : x + w = μ • (A⁻¹ *ᵥ x) := by
      calc
        x + w = (A⁻¹ * A) *ᵥ (x + w) := by
          rw [nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
        _ = A⁻¹ *ᵥ (A *ᵥ (x + w)) := by rw [← mulVec_mulVec]
        _ = μ • (A⁻¹ *ᵥ x) := by rw [hAxw, mulVec_smul]
    have hAt : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    have hwAx : w ⬝ᵥ (A *ᵥ x) = μ * (y ⬝ᵥ y) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hAt, hAw, dotProduct_comm, hxBy]
    have hxAw : x ⬝ᵥ (A *ᵥ w) = μ * (y ⬝ᵥ y) := by
      rw [hAw, hxBy]
    have hwAw : w ⬝ᵥ (A *ᵥ w) = y ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ y) := by
      rw [hAw, dotProduct_transpose_mulVec, show w = A⁻¹ *ᵥ (Bᵀ *ᵥ y) from rfl,
        mulVec_mulVec, mulVec_mulVec]
    have h1 : (x + w) ⬝ᵥ (A *ᵥ (x + w)) = μ ^ 2 * (x ⬝ᵥ (A⁻¹ *ᵥ x)) := by
      rw [hAxw, hxw, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm]
      ring
    have h2 : (x + w) ⬝ᵥ (A *ᵥ (x + w)) =
        x ⬝ᵥ (A *ᵥ x) + 2 * (μ * (y ⬝ᵥ y)) + y ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ y) := by
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hxAw, hwAx, hwAw]
      ring
    linarith
  have hinv := inverseBounds ⟨⟨0, hn⟩⟩ hA x
  have hxA_lo : a * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := lower ⟨⟨0, hn⟩⟩ hA.isHermitian x
  have hxA_hi : x ⬝ᵥ (A *ᵥ x) ≤ b * (x ⬝ᵥ x) := upper ⟨⟨0, hn⟩⟩ hA.isHermitian x
  have hSy_lo : s * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ y) :=
    lower ⟨⟨0, hm⟩⟩ (schurHermitian hA B) y
  have hSy_hi : y ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ y) ≤ Smax * (y ⬝ᵥ y) :=
    upper ⟨⟨0, hm⟩⟩ (schurHermitian hA B) y
  have h_quad_Smax : μ ^ 2 - b * μ - b * Smax ≤ 0 := by
    have hmul : (-μ) * (y ⬝ᵥ y) ≤ (b - μ) * (x ⬝ᵥ x) := by linarith only [hxAx, hxA_hi]
    have hstep : (-μ) ^ 2 * (y ⬝ᵥ y) ≤
        b * (y ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ y) + μ * (y ⬝ᵥ y)) := by
      have h1 : b * (y ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ y) + μ * (y ⬝ᵥ y)) =
          μ ^ 2 * (b * (x ⬝ᵥ (A⁻¹ *ᵥ x))) + b * (-μ) * (x ⬝ᵥ x) := by
        rw [hS_id]; ring
      have h2 : μ ^ 2 * (x ⬝ᵥ x) ≤ μ ^ 2 * (b * (x ⬝ᵥ (A⁻¹ *ᵥ x))) :=
        mul_le_mul_of_nonneg_left hinv.2 (sq_nonneg μ)
      have h3 : (-μ) * ((-μ) * (y ⬝ᵥ y)) ≤ (-μ) * ((b - μ) * (x ⬝ᵥ x)) :=
        mul_le_mul_of_nonneg_left hmul (by linarith only [hμ])
      linarith only [h1, h2, h3]
    have hby : (-μ) * (b - μ) * (y ⬝ᵥ y) ≤ b * Smax * (y ⬝ᵥ y) := by
      have hmulS := mul_le_mul_of_nonneg_left hSy_hi hb.le
      linarith only [hstep, hmulS]
    have hdiv : (-μ) * (b - μ) ≤ b * Smax := le_of_mul_le_mul_right hby hy_pos
    linarith only [hdiv]
  have h_quad_s : 0 ≤ μ ^ 2 - a * μ - a * s := by
    have hmul : (a - μ) * (x ⬝ᵥ x) ≤ (-μ) * (y ⬝ᵥ y) := by linarith only [hxAx, hxA_lo]
    have hstep : a * (y ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ y) + μ * (y ⬝ᵥ y)) ≤
        (-μ) ^ 2 * (y ⬝ᵥ y) := by
      have h1 : a * (y ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ y) + μ * (y ⬝ᵥ y)) =
          μ ^ 2 * (a * (x ⬝ᵥ (A⁻¹ *ᵥ x))) + a * (-μ) * (x ⬝ᵥ x) := by
        rw [hS_id]; ring
      have h2 : μ ^ 2 * (a * (x ⬝ᵥ (A⁻¹ *ᵥ x))) ≤ μ ^ 2 * (x ⬝ᵥ x) :=
        mul_le_mul_of_nonneg_left hinv.1 (sq_nonneg μ)
      have h3 : (-μ) * ((a - μ) * (x ⬝ᵥ x)) ≤ (-μ) * ((-μ) * (y ⬝ᵥ y)) :=
        mul_le_mul_of_nonneg_left hmul (by linarith only [hμ])
      linarith only [h1, h2, h3]
    have hay : a * s * (y ⬝ᵥ y) ≤ (-μ) * (a - μ) * (y ⬝ᵥ y) := by
      have hmulS := mul_le_mul_of_nonneg_left hSy_lo ha.le
      linarith only [hstep, hmulS]
    have hdiv : a * s ≤ (-μ) * (a - μ) := le_of_mul_le_mul_right hay hy_pos
    linarith only [hdiv]
  have h_lo_Smax : (b - Real.sqrt (b ^ 2 + 4 * b * Smax)) / 2 ≤ μ := by
    have := quad_lower hb (mul_pos hb hS) h_quad_Smax
    simpa [mul_assoc] using this
  have h_hi_s : μ ≤ (a - Real.sqrt (a ^ 2 + 4 * a * s)) / 2 := by
    have := quad_upper_neg ha (mul_pos ha hs) hμ h_quad_s
    simpa [mul_assoc] using this
  have h_gt_negS : -Smax < μ := by
    have hsq : Real.sqrt (b ^ 2 + 4 * b * Smax) ^ 2 = b ^ 2 + 4 * b * Smax :=
      Real.sq_sqrt (by positivity)
    have hnn : 0 ≤ Real.sqrt (b ^ 2 + 4 * b * Smax) := Real.sqrt_nonneg _
    have hlt : Real.sqrt (b ^ 2 + 4 * b * Smax) < b + 2 * Smax := by
      nlinarith only [hsq, hnn, hb, hS]
    linarith only [h_lo_Smax, hlt]
  refine ⟨h_lo_Q, h_hi_q, h_lo_Smax, h_hi_s, h_gt_negS, ?_⟩
  intro hsa
  exact h_hi_s.trans (axelsson_golden ha hs hsa)

private lemma universal_part :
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
  intro m n hm hn _ A B hA hr a b s Smax q Q c
  have ha : 0 < a := positive_min ⟨⟨0, hn⟩⟩ hA
  have hb : 0 < b := positive_max ⟨⟨0, hn⟩⟩ hA
  have hs : 0 < s := positive_min ⟨⟨0, hm⟩⟩ (schur_posDef hA hr)
  have hQ : 0 < Q := positive_max ⟨⟨0, hm⟩⟩ (gram_posDef hr)
  have bounds (x : Fin m → ℝ) :
      a * (x ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ x)) ≤ x ⬝ᵥ ((B * Bᵀ) *ᵥ x) ∧
      x ⬝ᵥ ((B * Bᵀ) *ᵥ x) ≤ b * (x ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ x)) := by
    simp only [← mulVec_mulVec, dotProduct_mulVec x B, mulVec_transpose]
    exact inverseBounds ⟨⟨0, hn⟩⟩ hA (x ᵥ* B)
  have h_as_le_q : a * s ≤ q := by
    apply testMin ⟨⟨0, hm⟩⟩ (gramHermitian B)
    intro x
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (lower ⟨⟨0, hm⟩⟩ (schurHermitian hA B) x) ha.le).trans
      (bounds x).1
  have h_q_le_bs : q ≤ b * s := by
    rw [mul_comm b, ← div_le_iff₀ hb]
    apply testMin ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
    intro x
    rw [div_mul_eq_mul_div, div_le_iff₀ hb, mul_comm _ b]
    exact (lower ⟨⟨0, hm⟩⟩ (gramHermitian B) x).trans (bounds x).2
  have h_aS_le_Q : a * Smax ≤ Q := by
    rw [mul_comm a, ← le_div_iff₀ ha]
    apply testMax ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
    intro x
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm _ a]
    exact (bounds x).1.trans (upper ⟨⟨0, hm⟩⟩ (gramHermitian B) x)
  have h_Q_le_bS : Q ≤ b * Smax := by
    apply testMax ⟨⟨0, hm⟩⟩ (gramHermitian B)
    intro x
    rw [mul_assoc]
    exact (bounds x).2.trans
      (mul_le_mul_of_nonneg_left (upper ⟨⟨0, hm⟩⟩ (schurHermitian hA B) x) hb.le)
  have h_suff : (q ≤ a ^ 2 ∨ (m = n ∧ Q ≤ a * b)) → s ≤ a := by
    rintro (h1 | ⟨heq, h2⟩)
    · rw [sq] at h1
      exact le_of_mul_le_mul_left (h_as_le_q.trans h1) ha
    · have hbs : b * s ≤ Q := square_schur_upper hm hn heq hA hr
      exact le_of_mul_le_mul_left (hbs.trans (by linarith)) hb
  have hc_lo_Q : (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2 ≤ c := saddle_lower_Q hm hn hA hr
  have hc_hi_Q : c ≤ (b - Real.sqrt (b ^ 2 + 4 * Q)) / 2 := saddle_upper_Q hm hn hA hr
  have hc_hi_S : c ≤ (a - Real.sqrt (a ^ 2 + 4 * a * Smax)) / 2 := saddle_upper_Smax hm hn hA hr
  have hc_neg : c < 0 := lt_of_le_of_lt hc_hi_Q (neg_root_lt_zero hb hQ)
  have hc_lo_S : (b - Real.sqrt (b ^ 2 + 4 * b * Smax)) / 2 ≤ c := by
    obtain ⟨i, hi⟩ := attained_min ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B)
    have hneg := saddle_neg_eig_bounds hm hn hA hr i (hi.symm ▸ hc_neg)
    simpa [hi] using hneg.2.2.1
  refine ⟨⟨hs, h_as_le_q, h_q_le_bs, h_aS_le_Q, h_Q_le_bS, h_suff⟩,
    ⟨hc_lo_Q, hc_hi_Q, hc_lo_S, hc_hi_S⟩, ?_⟩
  intro i μ hμ
  exact saddle_neg_eig_bounds hm hn hA hr i hμ

end UniversalBounds

section SharpnessWitnesses

private def rectDiag {m n : ℕ} (w : Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if i.val = j.val then w i else 0

private lemma diagonal_posDef {k : ℕ} {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  have hH : (Matrix.diagonal d).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  refine ⟨hH, ?_⟩
  intro x hx
  simp only [star_trivial]
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hinner : ∀ i : Fin k, (x.sum fun j xj => x i * diagonal d i j * xj) = d i * x i ^ 2 := by
    intro i
    rw [Finsupp.sum]
    by_cases hi : i ∈ x.support
    · rw [Finset.sum_eq_single i]
      · simp [sq]; ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact (h hi).elim
    · have hxi : x i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [hxi]
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, hi₀, ?_⟩
  · dsimp only
    rw [hinner i]
    have := hd i
    positivity
  · dsimp only
    rw [hinner i₀]
    have := hd i₀
    have hxi₀ : x i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
    positivity

private lemma diagonal_leastEigenvalue {k : ℕ} (hk : 0 < k) {d : Fin k → ℝ}
    (hD : (Matrix.diagonal d).IsHermitian) {a : ℝ}
    (hlo : ∀ i, a ≤ d i) (hatt : ∃ i, d i = a) :
    leastEigenvalue ⟨⟨0, hk⟩⟩ hD = a := by
  apply le_antisymm
  · obtain ⟨i₀, hi₀⟩ := hatt
    let e : Fin k → ℝ := Pi.single i₀ 1
    have he_norm : e ⬝ᵥ e = 1 := by
      simp [e, dotProduct, Pi.single_apply]
    have he_quad : e ⬝ᵥ (Matrix.diagonal d *ᵥ e) = a := by
      simp [e, dotProduct, mulVec_diagonal, Pi.single_apply, hi₀]
    exact min_le_of_rayleigh ⟨⟨0, hk⟩⟩ hD e (by linarith) a (by rw [he_norm, he_quad, mul_one])
  · apply testMin ⟨⟨0, hk⟩⟩ hD a
    intro x
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h1 := hlo i
    have hsq : 0 ≤ x i * x i := mul_self_nonneg (x i)
    nlinarith

private lemma diagonal_greatestEigenvalue {k : ℕ} (hk : 0 < k) {d : Fin k → ℝ}
    (hD : (Matrix.diagonal d).IsHermitian) {b : ℝ}
    (hhi : ∀ i, d i ≤ b) (hatt : ∃ i, d i = b) :
    greatestEigenvalue ⟨⟨0, hk⟩⟩ hD = b := by
  apply le_antisymm
  · apply testMax ⟨⟨0, hk⟩⟩ hD b
    intro x
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h1 := hhi i
    have hsq : 0 ≤ x i * x i := mul_self_nonneg (x i)
    nlinarith
  · obtain ⟨i₀, hi₀⟩ := hatt
    let e : Fin k → ℝ := Pi.single i₀ 1
    have he_norm : e ⬝ᵥ e = 1 := by
      simp [e, dotProduct, Pi.single_apply]
    have he_quad : e ⬝ᵥ (Matrix.diagonal d *ᵥ e) = b := by
      simp [e, dotProduct, mulVec_diagonal, Pi.single_apply, hi₀]
    exact le_max_of_rayleigh ⟨⟨0, hk⟩⟩ hD e (by linarith) b (by rw [he_norm, he_quad, mul_one])

private lemma rectDiag_rank {m n : ℕ} (hmn : m ≤ n) {w : Fin m → ℝ}
    (hw : ∀ i, w i ≠ 0) : (rectDiag (n := n) w).rank = m := by
  have hinj : Function.Injective (rectDiag (n := n) w).vecMul := by
    intro y₁ y₂ hy
    ext i
    have hj := congrFun hy ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
    have hcalc : ∀ y : Fin m → ℝ,
        (y ᵥ* rectDiag (n := n) w) ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ = y i * w i := by
      intro y
      simp only [vecMul, dotProduct, rectDiag, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
        simp [hne]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    dsimp only at hj
    rw [hcalc y₁, hcalc y₂] at hj
    exact mul_right_cancel₀ (hw i) hj
  rw [vecMul_injective_iff, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin,
    Set.finrank, ← rank_eq_finrank_span_row] at hinj
  exact hinj.symm

private lemma rectDiag_gram {m n : ℕ} (hmn : m ≤ n) (w : Fin m → ℝ) :
    rectDiag (n := n) w * (rectDiag (n := n) w)ᵀ = Matrix.diagonal (fun i => w i ^ 2) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rectDiag, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    rw [Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩]
    · simp [sq]
    · intro k _ hk
      have hne : i.val ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : i.val = k.val
    · have hjk : j.val ≠ k.val := fun h => hij (Fin.ext (hik.trans h.symm))
      simp [hik, hjk]
    · simp [hik]

private lemma inv_diagonal_eq {k : ℕ} {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

private lemma rectDiag_schur {m n : ℕ} (hmn : m ≤ n) {d : Fin n → ℝ}
    (hd : ∀ j, d j ≠ 0) (w : Fin m → ℝ) :
    rectDiag (n := n) w * (Matrix.diagonal d)⁻¹ * (rectDiag (n := n) w)ᵀ =
      Matrix.diagonal (fun i => w i ^ 2 / d ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) := by
  rw [inv_diagonal_eq hd]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rectDiag, Matrix.of_apply,
    Matrix.diagonal_apply]
  have hmid : ∀ k : Fin n,
      (∑ x : Fin n, (if i.val = x.val then w i else 0) * if x = k then (d x)⁻¹ else 0) =
        if i.val = k.val then w i * (d k)⁻¹ else 0 := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk; simp [hxk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hmid]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    rw [Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩]
    · simp [sq, div_eq_mul_inv]; ring
    · intro k _ hk
      have hne : i.val ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : i.val = k.val
    · have hjk : j.val ≠ k.val := fun h => hij (Fin.ext (hik.trans h.symm))
      simp [hik, hjk]
    · simp [hik]

private lemma sharpness_lower_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ n)
    {a b q Q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hn1 : n = 1 → a = b)
    (hq : 0 < q) (hqQ : q ≤ Q) (hm1 : m = 1 → q = Q) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (hA : A.PosDef),
      B.rank = m ∧
      leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = a ∧
      greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = b ∧
      leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = q ∧
      greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = Q ∧
      leastEigenvalue ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) =
        (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2 := by
  let d : Fin n → ℝ := fun i => if i.val = 0 then a else b
  let w : Fin m → ℝ := fun i => if i.val = 0 then Real.sqrt Q else Real.sqrt q
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  let B : Matrix (Fin m) (Fin n) ℝ := rectDiag w
  have hd_pos : ∀ i, 0 < d i := by
    intro i; dsimp only [d]; split_ifs <;> linarith
  have hA : A.PosDef := diagonal_posDef hd_pos
  have hw_ne : ∀ i, w i ≠ 0 := by
    intro i; dsimp only [w]; split_ifs
    · exact (Real.sqrt_pos.mpr (by linarith)).ne'
    · exact (Real.sqrt_pos.mpr hq).ne'
  have hr : B.rank = m := rectDiag_rank hmn hw_ne
  have ha_eq : leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = a := by
    apply diagonal_leastEigenvalue hn hA.isHermitian
    · intro i; dsimp only [d]; split_ifs <;> linarith
    · exact ⟨⟨0, hn⟩, by simp [d]⟩
  have hb_eq : greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = b := by
    apply diagonal_greatestEigenvalue hn hA.isHermitian
    · intro i; dsimp only [d]; split_ifs <;> linarith
    · by_cases h1 : n = 1
      · exact ⟨⟨0, hn⟩, by simp [d, hn1 h1]⟩
      · exact ⟨⟨1, by omega⟩, by simp [d]⟩
  have hBB : B * Bᵀ = Matrix.diagonal (fun i => if i.val = 0 then Q else q) := by
    rw [rectDiag_gram hmn w]
    congr 1; ext i; dsimp only [w]; split_ifs
    · exact Real.sq_sqrt (by linarith)
    · exact Real.sq_sqrt hq.le
  have hq_eq : leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = q := by
    have hD : (Matrix.diagonal (fun i : Fin m => if i.val = 0 then Q else q)).IsHermitian := by
      rw [← hBB]; exact gramHermitian B
    have heq : leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = leastEigenvalue ⟨⟨0, hm⟩⟩ hD := by
      congr 1
    rw [heq]
    apply diagonal_leastEigenvalue hm hD
    · intro i; split_ifs <;> linarith
    · by_cases h1 : m = 1
      · exact ⟨⟨0, hm⟩, by simp [hm1 h1]⟩
      · exact ⟨⟨1, by omega⟩, by simp⟩
  have hQ_eq : greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = Q := by
    have hD : (Matrix.diagonal (fun i : Fin m => if i.val = 0 then Q else q)).IsHermitian := by
      rw [← hBB]; exact gramHermitian B
    have heq : greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = greatestEigenvalue ⟨⟨0, hm⟩⟩ hD := by
      congr 1
    rw [heq]
    apply diagonal_greatestEigenvalue hm hD
    · intro i; split_ifs <;> linarith
    · exact ⟨⟨0, hm⟩, by simp⟩
  have hc_eq : leastEigenvalue ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) =
      (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2 := by
    let r := (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2
    have hQ : 0 < Q := by linarith
    have hr_eq : r ^ 2 - a * r - Q = 0 := neg_root_eq ha.le hQ.le
    apply le_antisymm
    · let x : Fin n → ℝ := Pi.single ⟨0, hn⟩ r
      let y : Fin m → ℝ := Pi.single ⟨0, hm⟩ (Real.sqrt Q)
      let z : Fin n ⊕ Fin m → ℝ := Sum.elim x y
      have hx_norm : x ⬝ᵥ x = r ^ 2 := by
        simp [x, dotProduct, Pi.single_apply, sq]
      have hy_norm : y ⬝ᵥ y = Q := by
        simp [y, dotProduct, Pi.single_apply, Real.mul_self_sqrt hQ.le]
      have hz_norm : z ⬝ᵥ z = r ^ 2 + Q := by
        rw [elim_dotProduct_elim, hx_norm, hy_norm]
      have hz_pos : 0 < z ⬝ᵥ z := by rw [hz_norm]; positivity
      have hxAx : x ⬝ᵥ (A *ᵥ x) = a * r ^ 2 := by
        simp [x, A, d, dotProduct, mulVec_diagonal, Pi.single_apply, sq]; ring
      have hyBx : y ⬝ᵥ (B *ᵥ x) = Q * r := by
        simp only [dotProduct, mulVec, y, x, B, rectDiag, Matrix.of_apply, Pi.single_apply]
        rw [Finset.sum_eq_single ⟨0, hm⟩]
        · rw [if_pos rfl]
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp [w]
            rw [← mul_assoc, Real.mul_self_sqrt hQ.le]
          · intro k _ hk; simp [hk]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      apply min_le_of_rayleigh ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) z hz_pos r
      rw [saddle_quad_elim, hxAx, hyBx, hz_norm]
      nlinarith [hr_eq]
    · have hlo := saddle_lower_Q hm hn hA hr
      simpa [ha_eq, hQ_eq] using hlo
  exact ⟨A, B, hA, hr, ha_eq, hb_eq, hq_eq, hQ_eq, hc_eq⟩

private lemma exactness_schur_cond {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ n)
    {a b q Q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hn1 : n = 1 → a = b)
    (hq : 0 < q) (hqQ : q ≤ Q) (hm1 : m = 1 → q = Q) :
    (∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (hA : A.PosDef),
        B.rank = m →
        leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = a →
        greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = b →
        leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = q →
        greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = Q →
        leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B) ≤
          leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian) ↔
      (q ≤ a ^ 2 ∨ (m = n ∧ Q ≤ a * b)) := by
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hqa, hmn_cond⟩
    by_cases hlt : m < n
    · -- Case m < n: put a on first m coordinates, b on remaining n - m coordinates
      let d : Fin n → ℝ := fun i => if i.val < m then a else b
      let w : Fin m → ℝ := fun i => if i.val = 0 then Real.sqrt q else Real.sqrt Q
      let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
      let B : Matrix (Fin m) (Fin n) ℝ := rectDiag w
      have hd_pos : ∀ i, 0 < d i := by intro i; dsimp only [d]; split_ifs <;> linarith
      have hA : A.PosDef := diagonal_posDef hd_pos
      have hw_ne : ∀ i, w i ≠ 0 := by
        intro i; dsimp only [w]; split_ifs
        · exact (Real.sqrt_pos.mpr hq).ne'
        · exact (Real.sqrt_pos.mpr (by linarith)).ne'
      have hr : B.rank = m := rectDiag_rank hmn hw_ne
      have ha_eq : leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = a := by
        apply diagonal_leastEigenvalue hn hA.isHermitian
        · intro i; dsimp only [d]; split_ifs <;> linarith
        · exact ⟨⟨0, hn⟩, by simp [d, hm]⟩
      have hb_eq : greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = b := by
        apply diagonal_greatestEigenvalue hn hA.isHermitian
        · intro i; dsimp only [d]; split_ifs <;> linarith
        · exact ⟨⟨m, hlt⟩, by simp [d]⟩
      have hBB : B * Bᵀ = Matrix.diagonal (fun i => if i.val = 0 then q else Q) := by
        rw [rectDiag_gram hmn w]
        congr 1; ext i; dsimp only [w]; split_ifs
        · exact Real.sq_sqrt hq.le
        · exact Real.sq_sqrt (by linarith)
      have hq_eq : leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = q := by
        have hD : (Matrix.diagonal (fun i : Fin m => if i.val = 0 then q else Q)).IsHermitian := by
          rw [← hBB]; exact gramHermitian B
        have heq : leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = leastEigenvalue ⟨⟨0, hm⟩⟩ hD := by
          congr 1
        rw [heq]
        apply diagonal_leastEigenvalue hm hD
        · intro i; split_ifs <;> linarith
        · exact ⟨⟨0, hm⟩, by simp⟩
      have hQ_eq : greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = Q := by
        have hD : (Matrix.diagonal (fun i : Fin m => if i.val = 0 then q else Q)).IsHermitian := by
          rw [← hBB]; exact gramHermitian B
        have heq : greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) =
            greatestEigenvalue ⟨⟨0, hm⟩⟩ hD := by
          congr 1
        rw [heq]
        apply diagonal_greatestEigenvalue hm hD
        · intro i; split_ifs <;> linarith
        · by_cases h1 : m = 1
          · exact ⟨⟨0, hm⟩, by simp [hm1 h1]⟩
          · exact ⟨⟨1, by omega⟩, by simp⟩
      have hS_eq : B * A⁻¹ * Bᵀ =
          Matrix.diagonal (fun i : Fin m => (if i.val = 0 then q else Q) / a) := by
        rw [rectDiag_schur hmn (fun j => (hd_pos j).ne') w]
        congr 1; ext i
        have hi : i.val < m := i.isLt
        dsimp only [d, w]
        rw [if_pos hi]
        split_ifs
        · rw [Real.sq_sqrt hq.le]
        · rw [Real.sq_sqrt (by linarith)]
      have hs_ge : q / a ≤ leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B) := by
        have hD : (Matrix.diagonal (fun i : Fin m =>
            (if i.val = 0 then q else Q) / a)).IsHermitian := by
          rw [← hS_eq]; exact schurHermitian hA B
        have heq : leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B) =
            leastEigenvalue ⟨⟨0, hm⟩⟩ hD := by
          congr 1
        rw [heq]
        apply testMin ⟨⟨0, hm⟩⟩ hD (q / a)
        intro x
        simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have hle : q / a ≤ (if i.val = 0 then q else Q) / a := by
          split_ifs
          · exact le_rfl
          · exact div_le_div_of_nonneg_right hqQ ha.le
        have hsq : 0 ≤ x i * x i := mul_self_nonneg (x i)
        nlinarith
      have hle := hall A B hA hr ha_eq hb_eq hq_eq hQ_eq
      rw [ha_eq] at hle
      have hgt : a < q / a := (lt_div_iff₀ ha).mpr (by nlinarith)
      linarith
    · -- Case m = n: we have a * b < Q as well as a ^ 2 < q
      have heq : m = n := Nat.le_antisymm hmn (Nat.le_of_not_lt hlt)
      have hQab : a * b < Q := hmn_cond heq
      let d : Fin n → ℝ := fun i => if i.val + 1 < n then a else b
      let w : Fin m → ℝ := fun i => if i.val + 1 < m then Real.sqrt q else Real.sqrt Q
      let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
      let B : Matrix (Fin m) (Fin n) ℝ := rectDiag w
      have hd_pos : ∀ i, 0 < d i := by intro i; dsimp only [d]; split_ifs <;> linarith
      have hA : A.PosDef := diagonal_posDef hd_pos
      have hw_ne : ∀ i, w i ≠ 0 := by
        intro i; dsimp only [w]; split_ifs
        · exact (Real.sqrt_pos.mpr hq).ne'
        · exact (Real.sqrt_pos.mpr (by linarith)).ne'
      have hr : B.rank = m := rectDiag_rank hmn hw_ne
      have ha_eq : leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = a := by
        apply diagonal_leastEigenvalue hn hA.isHermitian
        · intro i; dsimp only [d]; split_ifs <;> linarith
        · by_cases h1 : n = 1
          · exact ⟨⟨0, hn⟩, by simp [d, h1, hn1 h1]⟩
          · exact ⟨⟨0, hn⟩, by simp [d]; omega⟩
      have hb_eq : greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = b := by
        apply diagonal_greatestEigenvalue hn hA.isHermitian
        · intro i; dsimp only [d]; split_ifs <;> linarith
        · exact ⟨⟨n - 1, by omega⟩, by simp [d]; omega⟩
      have hBB : B * Bᵀ = Matrix.diagonal (fun i => if i.val + 1 < m then q else Q) := by
        rw [rectDiag_gram hmn w]
        congr 1; ext i; dsimp only [w]; split_ifs
        · exact Real.sq_sqrt hq.le
        · exact Real.sq_sqrt (by linarith)
      have hq_eq : leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = q := by
        have hD : (Matrix.diagonal (fun i : Fin m => if i.val + 1 < m then q else Q)).IsHermitian := by
          rw [← hBB]; exact gramHermitian B
        have heq1 : leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = leastEigenvalue ⟨⟨0, hm⟩⟩ hD := by
          congr 1
        rw [heq1]
        apply diagonal_leastEigenvalue hm hD
        · intro i; split_ifs <;> linarith
        · by_cases h1 : m = 1
          · exact ⟨⟨0, hm⟩, by simp [h1, hm1 h1]⟩
          · exact ⟨⟨0, hm⟩, by simp; omega⟩
      have hQ_eq : greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = Q := by
        have hD : (Matrix.diagonal (fun i : Fin m => if i.val + 1 < m then q else Q)).IsHermitian := by
          rw [← hBB]; exact gramHermitian B
        have heq1 : greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) =
            greatestEigenvalue ⟨⟨0, hm⟩⟩ hD := by
          congr 1
        rw [heq1]
        apply diagonal_greatestEigenvalue hm hD
        · intro i; split_ifs <;> linarith
        · exact ⟨⟨m - 1, by omega⟩, by simp; omega⟩
      have hS_eq : B * A⁻¹ * Bᵀ =
          Matrix.diagonal (fun i : Fin m => if i.val + 1 < m then q / a else Q / b) := by
        rw [rectDiag_schur hmn (fun j => (hd_pos j).ne') w]
        congr 1; ext i
        dsimp only [d, w]
        by_cases hi : i.val + 1 < m
        · have hin : i.val + 1 < n := by omega
          simp [hi, hin, Real.sq_sqrt hq.le]
        · have hin : ¬ (i.val + 1 < n) := by omega
          simp [hi, hin, Real.sq_sqrt (by linarith : 0 ≤ Q)]
      let t := min (q / a) (Q / b)
      have ht_gt : a < t := by
        apply lt_min
        · exact (lt_div_iff₀ ha).mpr (by nlinarith)
        · exact (lt_div_iff₀ (by linarith : 0 < b)).mpr (by nlinarith)
      have hs_ge : t ≤ leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B) := by
        have hD : (Matrix.diagonal (fun i : Fin m =>
            if i.val + 1 < m then q / a else Q / b)).IsHermitian := by
          rw [← hS_eq]; exact schurHermitian hA B
        have heq1 : leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B) =
            leastEigenvalue ⟨⟨0, hm⟩⟩ hD := by
          congr 1
        rw [heq1]
        apply testMin ⟨⟨0, hm⟩⟩ hD t
        intro x
        simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have hle : t ≤ if i.val + 1 < m then q / a else Q / b := by
          split_ifs
          · exact min_le_left _ _
          · exact min_le_right _ _
        have hsq : 0 ≤ x i * x i := mul_self_nonneg (x i)
        nlinarith
      have hle := hall A B hA hr ha_eq hb_eq hq_eq hQ_eq
      rw [ha_eq] at hle
      linarith
  · intro hcond A B hA hr ha_eq hb_eq hq_eq hQ_eq
    have huniv := (universal_part m n hm hn hmn A B hA hr).1
    have hsuff := huniv.2.2.2.2.2
    rw [ha_eq, hb_eq, hq_eq, hQ_eq] at hsuff
    rw [ha_eq]
    exact hsuff hcond

end SharpnessWitnesses

end OMA.P_mo_346449_c3

theorem OMA.solution : type_of% @OMA.S_mo_346449_c3.main := by
  refine ⟨OMA.P_mo_346449_c3.universal_part, ?_⟩
  intro m n hm hn hmn a b q Q ha hab hn1 hq hqQ hm1
  exact ⟨OMA.P_mo_346449_c3.sharpness_lower_bound hm hn hmn ha hab hn1 hq hqQ hm1,
    OMA.P_mo_346449_c3.exactness_schur_cond hm hn hmn ha hab hn1 hq hqQ hm1⟩
