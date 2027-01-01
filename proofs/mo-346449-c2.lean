import OMAStatements.S_mo_346449_c2

open Matrix OMA.S_mo_346449_c2

namespace SchurBounds

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

private lemma attained (hn : 0 < n) (h : A.IsHermitian) :
    ∃ i, h.eigenvalues i = leastEigenvalue hn h := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image h.eigenvalues) (Finset.univ_nonempty.image _))
  exact ⟨i, hi⟩

private lemma positive (hn : 0 < n) (h : A.PosDef) :
    0 < leastEigenvalue hn h.isHermitian := by
  obtain ⟨i, hi⟩ := attained hn h.isHermitian
  exact hi ▸ h.eigenvalues_pos i

private lemma lower (hn : 0 < n) (h : A.IsHermitian) (x : Fin n → ℝ) :
    leastEigenvalue hn h * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  let a := leastEigenvalue hn h
  have H : (A - a • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    h.sub (isHermitian_one.smul (by exact star_trivial a))
  have P : (A - a • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    apply H.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    have hi : H.eigenvalues i + a ∈ spectrum ℝ A := by
      rw [spectrum.add_mem_iff, Algebra.algebraMap_eq_smul_one, add_comm, ← sub_eq_add_neg]
      exact H.eigenvalues_mem_spectrum_real i
    rw [h.spectrum_real_eq_range_eigenvalues] at hi
    obtain ⟨j, hj⟩ := hi
    have ha : a ≤ h.eigenvalues j :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact le_of_add_le_add_right (by rw [zero_add, ← hj]; exact ha : 0 + a ≤ H.eigenvalues i + a)
  have px := P.dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at px
  exact sub_nonneg.mp px

private lemma upper (hn : 0 < n) (h : A.IsHermitian) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ greatestEigenvalue hn h * (x ⬝ᵥ x) := by
  let b := greatestEigenvalue hn h
  have H : (b • (1 : Matrix (Fin n) (Fin n) ℝ) - A).IsHermitian :=
    (isHermitian_one.smul (by exact star_trivial b)).sub h
  have P : (b • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef := by
    apply H.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    have hi : b - H.eigenvalues i ∈ spectrum ℝ A := by
      have ht := H.eigenvalues_mem_spectrum_real i
      rw [spectrum.mem_iff] at ht ⊢
      rw [map_sub, ← IsUnit.neg_iff, Algebra.algebraMap_eq_smul_one b]
      convert ht using 2
      abel
    rw [h.spectrum_real_eq_range_eigenvalues] at hi
    obtain ⟨j, hj⟩ := hi
    have hb : h.eigenvalues j ≤ b :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [hj] at hb
    change (0 : ℝ) ≤ H.eigenvalues i
    exact (sub_le_sub_iff_left b).mp (by rw [sub_zero]; exact hb)
  have px := P.dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at px
  exact sub_nonneg.mp px

private lemma testMin (hn : 0 < n) (h : A.IsHermitian) (c : ℝ)
    (hc : ∀ x : Fin n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    c ≤ leastEigenvalue hn h := by
  obtain ⟨i, hi⟩ := attained hn h
  have hv := hc ⇑(h.eigenvectorBasis i)
  rw [h.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, hi] at hv
  have norm : ⇑(h.eigenvectorBasis i) ⬝ᵥ ⇑(h.eigenvectorBasis i) = (1 : ℝ) := by
    have e := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (h.eigenvectorBasis i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      h.eigenvectorBasis.orthonormal.1 i, RCLike.ofReal_one, one_pow] at e
    exact e
  simpa only [norm, mul_one] using hv

end SchurBounds

open SchurBounds

private lemma inverseBounds {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosDef) (u : Fin n → ℝ)
    (hb : 0 < greatestEigenvalue hn h.isHermitian) :
    leastEigenvalue hn h.isHermitian * (u ⬝ᵥ (A⁻¹ *ᵥ u)) ≤ u ⬝ᵥ u ∧
    u ⬝ᵥ u ≤ greatestEigenvalue hn h.isHermitian * (u ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  let y := A⁻¹ *ᵥ u
  let a := leastEigenvalue hn h.isHermitian
  let b := greatestEigenvalue hn h.isHermitian
  have hy : A *ᵥ y = u := by
    rw [show y = A⁻¹ *ᵥ u from rfl, mulVec_mulVec,
      mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp h.isUnit), one_mulVec]
  have ha : 0 < a := positive hn h
  change a * (u ⬝ᵥ y) ≤ u ⬝ᵥ u ∧ u ⬝ᵥ u ≤ b * (u ⬝ᵥ y)
  constructor
  · have hl : a * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A *ᵥ y) := lower hn h.isHermitian y
    rw [hy, dotProduct_comm y u] at hl
    have hs := (PosSemidef.one (n := Fin n) (R := ℝ)).dotProduct_mulVec_nonneg (u - a • y)
    rw [star_trivial, one_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      dotProduct_comm y u] at hs
    simp only [smul_eq_mul] at hs
    linarith only [hs, mul_le_mul_of_nonneg_left hl ha.le]
  · have hu : u ⬝ᵥ (A *ᵥ u) ≤ b * (u ⬝ᵥ u) := upper hn h.isHermitian u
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

theorem OMA.solution : type_of% @OMA.S_mo_346449_c2.main := by
  intro m n hm hn _ A B hA hr a b s q
  have inj : Function.Injective B.vecMul := by
    rw [vecMul_injective_iff, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin,
      Set.finrank, ← rank_eq_finrank_span_row]
    exact hr.symm
  have hp : (B * A⁻¹ * Bᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hA.inv.mul_mul_conjTranspose_same (B := B) inj
  have ha : 0 < a := positive hn hA
  have hb : 0 < b := by
    obtain ⟨i, _⟩ := attained hn hA.isHermitian
    exact lt_of_lt_of_le (hA.eigenvalues_pos i)
      (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have bounds (x : Fin m → ℝ) :
      a * (x ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ x)) ≤ x ⬝ᵥ ((B * Bᵀ) *ᵥ x) ∧
      x ⬝ᵥ ((B * Bᵀ) *ᵥ x) ≤ b * (x ⬝ᵥ ((B * A⁻¹ * Bᵀ) *ᵥ x)) := by
    simp only [← mulVec_mulVec, dotProduct_mulVec x B, mulVec_transpose]
    exact inverseBounds hn hA (x ᵥ* B) hb
  have hq : a * s ≤ q := by
    apply testMin hm (gramHermitian B)
    intro x
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (lower hm (schurHermitian hA B) x) ha.le).trans
      (bounds x).1
  refine ⟨positive hm hp, hq, ?_, ?_⟩
  · rw [mul_comm b, ← div_le_iff₀ hb]
    apply testMin hm (schurHermitian hA B)
    intro x
    rw [div_mul_eq_mul_div, div_le_iff₀ hb, mul_comm _ b]
    exact (lower hm (gramHermitian B) x).trans (bounds x).2
  · intro hc
    rw [sq] at hc
    exact le_of_mul_le_mul_left (hq.trans hc) ha
