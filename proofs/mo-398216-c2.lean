import OMAStatements.S_mo_398216_c2

namespace OMA_mo_398216_c2_proof

open MeasureTheory Matrix
open scoped ENNReal
open Classical
open OMA.S_mo_398216_c2

private abbrev BE (q : ℕ) := BlockEntries q
private abbrev SymVec (q : ℕ) := BE q → ℝ

private lemma blockLebesgue_eq_volume (q : ℕ) :
    blockLebesgue q = (volume : Measure (SymVec q)) := by
  unfold blockLebesgue
  simp_rw [← Real.volume_eq_stieltjes_id]
  rfl

private lemma symmetricBlock_isSymm {q : ℕ} (c : SymVec q) :
    (symmetricBlock c).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmetricBlock, Matrix.of_apply]
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
  · have : i = j := le_antisymm h1 h2; subst this; simp
  · simp [h1, h2]
  · simp [h1, h2]
  · exact (h1 (le_of_not_ge h2)).elim

private lemma symmetricBlock_isHermitian {q : ℕ} (c : SymVec q) :
    (symmetricBlock c).IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (symmetricBlock_isSymm c).eq

private lemma isOpen_posDef_sym (q : ℕ) :
    IsOpen {c : SymVec q | (symmetricBlock c).PosDef} := by
  by_cases hq : q = 0
  · subst hq
    convert isOpen_univ
    ext c; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨symmetricBlock_isHermitian c, fun x hx => (hx (funext fun i => i.elim0)).elim⟩
  have hS_closed : IsClosed (Set.univ.pi fun _ : Fin q => Set.Icc (-1 : ℝ) 1) :=
    isClosed_set_pi fun _ _ => isClosed_Icc
  let K : Set (Fin q → ℝ) := {v | ∑ i : Fin q, v i ^ 2 = 1}
  have hK_sub : K ⊆ Set.univ.pi fun _ : Fin q => Set.Icc (-1 : ℝ) 1 := by
    intro v hv i _
    have h1 : v i ^ 2 ≤ 1 := by
      calc v i ^ 2 ≤ ∑ j : Fin q, v j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
        _ = 1 := hv
    exact ⟨by nlinarith, by nlinarith⟩
  have hK_closed : IsClosed K :=
    isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  let F : SymVec q × (Fin q → ℝ) → ℝ := fun p => ∑ i : Fin q, ∑ j : Fin q, p.1 ⟨(min i j, max i j), min_le_max⟩ * p.2 i * p.2 j
  have hF_eq : ∀ (c : SymVec q) (v : Fin q → ℝ), F (c, v) = star v ⬝ᵥ (symmetricBlock c).mulVec v := by
    intro c v
    simp only [F, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hent : symmetricBlock c i j = c ⟨(min i j, max i j), min_le_max⟩ := by
      simp only [symmetricBlock, Matrix.of_apply]
      by_cases h : i ≤ j
      · simp [h, min_eq_left h, max_eq_right h]
      · have h2 : j ≤ i := le_of_not_ge h
        simp [h, min_eq_right h2, max_eq_left h2]
    rw [hent]; ring
  have hF_cont : Continuous F :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((continuous_apply (⟨(min i j, max i j), min_le_max⟩ : BE q)).comp continuous_fst).mul
        ((continuous_apply i).comp continuous_snd)).mul
        ((continuous_apply j).comp continuous_snd)
  let bad : Set (SymVec q) := Prod.fst '' ({p : SymVec q × (Fin q → ℝ) | F p ≤ 0} ∩ (Set.univ ×ˢ K))
  have hbad_closed : IsClosed bad := by
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
    let FK : SymVec q × K → ℝ := fun p => F (p.1, p.2.1)
    have hFK_cont : Continuous FK := hF_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hbad_eq : bad = Prod.fst '' {p : SymVec q × K | FK p ≤ 0} := by
      ext c; constructor
      · rintro ⟨⟨c', v⟩, ⟨hle, _, hv⟩, rfl⟩; exact ⟨(c', ⟨v, hv⟩), hle, rfl⟩
      · rintro ⟨⟨c', ⟨v, hv⟩⟩, hle, rfl⟩; exact ⟨(c', v), ⟨hle, trivial, hv⟩, rfl⟩
    rw [hbad_eq]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_le hFK_cont continuous_const)
  rw [show {c : SymVec q | (symmetricBlock c).PosDef} = badᶜ by
    ext c; constructor
    · intro hc hmem
      rcases hmem with ⟨⟨c', v⟩, ⟨hle, _, hvK⟩, rfl⟩
      have hv0 : v ≠ 0 := by intro h0; simp [K, h0] at hvK
      have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hc).2 hv0
      change F (c', v) ≤ 0 at hle
      rw [← hF_eq] at hp; linarith
    · intro hnot
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨symmetricBlock_isHermitian c, fun x hx => ?_⟩
      have hsq_pos : 0 < ∑ i : Fin q, x i ^ 2 := by
        have ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
        exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
      let s := Real.sqrt (∑ i : Fin q, x i ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hsq_pos
      let v : Fin q → ℝ := fun i => x i / s
      have hvK : v ∈ K := by
        simp only [K, Set.mem_setOf_eq, v, div_pow, ← Finset.sum_div]
        change (∑ i : Fin q, x i ^ 2) / s ^ 2 = 1
        rw [show s ^ 2 = ∑ i : Fin q, x i ^ 2 from Real.sq_sqrt (le_of_lt hsq_pos)]
        exact div_self (ne_of_gt hsq_pos)
      by_contra hle; push Not at hle
      have hFv : F (c, v) ≤ 0 := by
        rw [hF_eq]
        have : star v ⬝ᵥ (symmetricBlock c).mulVec v = (s ^ 2)⁻¹ * (star x ⬝ᵥ (symmetricBlock c).mulVec x) := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, v, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      exact hnot ⟨(c, v), ⟨hFv, trivial, hvK⟩, rfl⟩]
  exact hbad_closed.isOpen_compl

private lemma symmetricBlock_apply_le {q : ℕ} (c : SymVec q) (p : BE q) :
    symmetricBlock c p.1.1 p.1.2 = c p := by
  simp [symmetricBlock, p.2]

private lemma symmetricBlock_eq_of_isSymm {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.IsSymm) :
    symmetricBlock (fun p : BE q => M p.1.1 p.1.2) = M := by
  ext i j
  simp only [symmetricBlock, Matrix.of_apply]
  by_cases h : i ≤ j
  · simp [h]
  · simp only [dif_neg h]
    exact congrFun (congrFun hM i) j

private lemma symmetricBlock_add {q : ℕ} (c d : SymVec q) :
    symmetricBlock (c + d) = symmetricBlock c + symmetricBlock d := by
  ext i j; simp only [symmetricBlock, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> rfl

private lemma symmetricBlock_smul {q : ℕ} (r : ℝ) (c : SymVec q) :
    symmetricBlock (r • c) = r • symmetricBlock c := by
  ext i j; simp only [symmetricBlock, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> rfl

private lemma symmetricBlock_sub {q : ℕ} (c d : SymVec q) :
    symmetricBlock (c - d) = symmetricBlock c - symmetricBlock d := by
  ext i j; simp only [symmetricBlock, Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply]; split_ifs <;> rfl

private def symBlockLM (q : ℕ) : SymVec q →ₗ[ℝ] Matrix (Fin q) (Fin q) ℝ where
  toFun := symmetricBlock
  map_add' := symmetricBlock_add
  map_smul' := fun r c => symmetricBlock_smul r c

private noncomputable def blockL {q : ℕ} (a : ℝ) (b : Fin q → ℝ) :
    Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ :=
  Matrix.fromBlocks 1 0 (Matrix.of fun i _ => b i / a) 1

private noncomputable def blockLinv {q : ℕ} (a : ℝ) (b : Fin q → ℝ) :
    Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ :=
  Matrix.fromBlocks 1 0 (Matrix.of fun i _ => -(b i / a)) 1

private lemma blockL_mul_inv {q : ℕ} (a : ℝ) (b : Fin q → ℝ) :
    blockL a b * blockLinv a b = 1 := by
  simp only [blockL, blockLinv, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  ext i j
  cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]

private lemma blockLinv_mul_L {q : ℕ} (a : ℝ) (b : Fin q → ℝ) :
    blockLinv a b * blockL a b = 1 := by
  simp only [blockL, blockLinv, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  ext i j
  cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]

private lemma blockL_det {q : ℕ} (a : ℝ) (b : Fin q → ℝ) :
    (blockL a b).det = 1 := by
  simp [blockL, Matrix.det_fromBlocks_zero₁₂]

private lemma scaleMatrix_factor {q : ℕ} (a : ℝ) (ha : a ≠ 0) (b : Fin q → ℝ) (c : SymVec q) :
    let s : SymVec q := c - fun p => b p.1.1 * b p.1.2 / a
    scaleMatrix a b c =
      blockL a b *
        Matrix.fromBlocks (Matrix.of fun _ _ => a) 0 0 (symmetricBlock s) *
        (blockL a b)ᵀ := by
  intro s
  have hba : (Matrix.of fun i (_ : Unit) => b i / a) * (Matrix.of fun (_ : Unit) (_ : Unit) => a) =
      Matrix.of fun i (_ : Unit) => b i := by
    ext i u; simp [Matrix.mul_apply, div_mul_cancel₀ _ ha]
  have hbb : (Matrix.of fun i (_ : Unit) => b i / a) * (Matrix.of fun (_ : Unit) (_ : Unit) => a) *
      (Matrix.of fun (_ : Unit) j => b j / a) =
      Matrix.of fun i j => b i * b j / a := by
    rw [hba]; ext i j; simp [Matrix.mul_apply]; ring
  have hT : (blockL a b)ᵀ =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun (_ : Unit) j => b j / a) 0 (1 : Matrix (Fin q) (Fin q) ℝ) := by
    ext i j; cases i <;> cases j <;> simp [blockL, Matrix.fromBlocks, Matrix.one_apply, eq_comm]
  have hab : (Matrix.of fun (_ : Unit) (_ : Unit) => a) * (Matrix.of fun (_ : Unit) j => b j / a) =
      Matrix.of fun (_ : Unit) j => b j := by
    ext u j; simp [Matrix.mul_apply, mul_div_cancel₀ _ ha]
  have hbb' : (Matrix.of fun i (_ : Unit) => b i) * (Matrix.of fun (_ : Unit) j => b j / a) =
      Matrix.of fun i j => b i * b j / a := by
    rw [← hba]; exact hbb
  rw [hT]
  simp only [blockL, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [hba, hab, hbb']
  ext i j
  cases i with
  | inl u => cases j with
    | inl v => simp [scaleMatrix, Matrix.fromBlocks]
    | inr j => simp [scaleMatrix, Matrix.fromBlocks, div_mul_cancel₀ _ ha]
  | inr i => cases j with
    | inl u => simp [scaleMatrix, Matrix.fromBlocks]
    | inr j =>
      simp only [scaleMatrix, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.of_apply,
        symmetricBlock, s, Pi.sub_apply]
      by_cases h : i ≤ j
      · simp [h]
      · simp [h]; ring

private lemma scaleMatrix_posDef_iff {q : ℕ} (a : ℝ) (ha : 0 < a) (b : Fin q → ℝ) (c : SymVec q) :
    (scaleMatrix a b c).PosDef ↔ (symmetricBlock (c - fun p => b p.1.1 * b p.1.2 / a)).PosDef := by
  set s : SymVec q := c - fun p => b p.1.1 * b p.1.2 / a
  have hfac := scaleMatrix_factor a ha.ne' b c
  have hunit : IsUnit (blockL a b) :=
    ⟨⟨blockL a b, blockLinv a b, blockL_mul_inv a b, blockLinv_mul_L a b⟩, rfl⟩
  have hdiag : (Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a) 0 0 (symmetricBlock s)).PosDef ↔
      (symmetricBlock s).PosDef := by
    constructor
    · intro h
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨symmetricBlock_isHermitian s, fun x hx => ?_⟩
      have hz : Sum.elim (fun _ : Unit => (0 : ℝ)) x ≠ 0 := by
        intro h0; exact hx (funext fun i => by simpa using congrFun h0 (Sum.inr i))
      have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp h).2 hz
      simpa [dotProduct, Matrix.mulVec, Matrix.fromBlocks, Fintype.sum_sum_type] using hp
    · intro h
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun z hz => ?_⟩
      · ext i j
        cases i <;> cases j <;> simp [Matrix.IsHermitian, Matrix.conjTranspose_apply, Matrix.fromBlocks]
        exact congrFun (congrFun h.isHermitian.eq _) _
      · have heq : star z ⬝ᵥ (Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a) 0 0 (symmetricBlock s)).mulVec z =
            a * (z (Sum.inl ())) ^ 2 +
              star (z ∘ Sum.inr) ⬝ᵥ (symmetricBlock s).mulVec (z ∘ Sum.inr) := by
          simp [dotProduct, Matrix.mulVec, Matrix.fromBlocks, Fintype.sum_sum_type, sq]
          ring
        rw [heq]
        by_cases hr : z ∘ Sum.inr = 0
        · have hl : z (Sum.inl ()) ≠ 0 := by
            intro h0; apply hz; funext i; cases i with
            | inl u => cases u; exact h0
            | inr j => exact congrFun hr j
          have : star (z ∘ Sum.inr) ⬝ᵥ (symmetricBlock s).mulVec (z ∘ Sum.inr) = 0 := by simp [hr]
          rw [this, add_zero]
          positivity
        · have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp h).2 hr
          have hnn : 0 ≤ a * (z (Sum.inl ())) ^ 2 := by positivity
          linarith
  rw [← hdiag, hfac]
  constructor
  · intro h
    have h1 : Matrix.fromBlocks (Matrix.of fun _ _ => a) 0 0 (symmetricBlock s) =
        blockLinv a b * (blockL a b *
          Matrix.fromBlocks (Matrix.of fun _ _ => a) 0 0 (symmetricBlock s) *
          (blockL a b)ᵀ) * (blockLinv a b)ᵀ := by
      have hT : (blockL a b)ᵀ * (blockLinv a b)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, blockLinv_mul_L, Matrix.transpose_one]
      calc _ = (blockLinv a b * blockL a b) * _ * ((blockL a b)ᵀ * (blockLinv a b)ᵀ) := by
              rw [blockLinv_mul_L, hT, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1]
    have hhs : (blockL a b * Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a) 0 0 (symmetricBlock s) * (blockL a b)ᵀ)ᵀ =
        blockL a b * Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a) 0 0 (symmetricBlock s) * (blockL a b)ᵀ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hhs]
      simp only [Matrix.mul_assoc], fun z hz => ?_⟩
    have hw : (blockLinv a b)ᵀ.mulVec z ≠ 0 := by
      intro h0; apply hz
      have hT : (blockL a b)ᵀ * (blockLinv a b)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, blockLinv_mul_L, Matrix.transpose_one]
      calc z = (1 : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ).mulVec z := (Matrix.one_mulVec z).symm
        _ = ((blockL a b)ᵀ * (blockLinv a b)ᵀ).mulVec z := by rw [hT]
        _ = (blockL a b)ᵀ.mulVec ((blockLinv a b)ᵀ.mulVec z) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by simp [h0]
    have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp h).2 hw
    have hqeq : star z ⬝ᵥ (blockLinv a b * (blockL a b * Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a) 0 0 (symmetricBlock s) * (blockL a b)ᵀ) * (blockLinv a b)ᵀ).mulVec z =
        star ((blockLinv a b)ᵀ.mulVec z) ⬝ᵥ (blockL a b * Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a) 0 0 (symmetricBlock s) * (blockL a b)ᵀ).mulVec ((blockLinv a b)ᵀ.mulVec z) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        show star z ᵥ* blockLinv a b = star ((blockLinv a b)ᵀ.mulVec z) by
          simp [Matrix.mulVec_transpose]]
    rw [hqeq]; exact hp
  · intro h
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        show (Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a) 0 0 (symmetricBlock s))ᵀ =
          Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a) 0 0 (symmetricBlock s) from
          by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq,
        Matrix.mul_assoc], fun z hz => ?_⟩
    have hw : (blockL a b)ᵀ.mulVec z ≠ 0 := by
      intro h0; apply hz
      have hT : (blockLinv a b)ᵀ * (blockL a b)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, blockL_mul_inv, Matrix.transpose_one]
      calc z = (1 : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ).mulVec z := (Matrix.one_mulVec z).symm
        _ = ((blockLinv a b)ᵀ * (blockL a b)ᵀ).mulVec z := by rw [hT]
        _ = (blockLinv a b)ᵀ.mulVec ((blockL a b)ᵀ.mulVec z) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by simp [h0]
    have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp h).2 hw
    have hqeq : star z ⬝ᵥ (blockL a b * Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a) 0 0 (symmetricBlock s) * (blockL a b)ᵀ).mulVec z =
        star ((blockL a b)ᵀ.mulVec z) ⬝ᵥ (Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a) 0 0 (symmetricBlock s)).mulVec ((blockL a b)ᵀ.mulVec z) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        show star z ᵥ* blockL a b = star ((blockL a b)ᵀ.mulVec z) by
          simp [Matrix.mulVec_transpose]]
    rw [hqeq]; exact hp

private lemma scaleMatrix_det {q : ℕ} (a : ℝ) (ha : a ≠ 0) (b : Fin q → ℝ) (c : SymVec q) :
    (scaleMatrix a b c).det =
      a * (symmetricBlock (c - fun p => b p.1.1 * b p.1.2 / a)).det := by
  rw [scaleMatrix_factor a ha b c, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    blockL_det, one_mul, mul_one, Matrix.det_fromBlocks_zero₁₂]
  simp [Matrix.det_unique]

private lemma reducedMatrix_posDef {q : ℕ} (a : ℝ) (b : Fin q → ℝ)
    (W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ) (ha : 0 < a) (hW : W.PosDef) :
    (reducedMatrix a b W).PosDef := by
  have hWh : W.IsSymm := by
    exact (by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hW.isHermitian : Wᵀ = W)
  have hM_symm : (reducedMatrix a b W).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, reducedMatrix, Matrix.of_apply]
    have hij := congrFun (congrFun hWh.eq (Sum.inr i)) (Sum.inr j)
    simp only [Matrix.transpose_apply] at hij
    rw [hij]; ring
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM_symm.eq,
    fun x hx => ?_⟩
  let z : Unit ⊕ Fin q → ℝ := Sum.elim (fun _ => -(∑ j : Fin q, b j * x j) / a) x
  have hz : z ≠ 0 := by
    intro h0; apply hx; funext i; simpa [z] using congrFun h0 (Sum.inr i)
  have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hW).2 hz
  have heq : star z ⬝ᵥ W.mulVec z = star x ⬝ᵥ (reducedMatrix a b W).mulVec x := by
    have hsym_u : ∀ j : Fin q, W (Sum.inl ()) (Sum.inr j) = W (Sum.inr j) (Sum.inl ()) := fun j =>
      congrFun (congrFun hWh.eq (Sum.inr j)) (Sum.inl ())
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
      z, Sum.elim_inl, Sum.elim_inr, reducedMatrix, Matrix.of_apply, hsym_u]
    have hs1 : ∑ i : Fin q, x i * (W (Sum.inr i) (Sum.inl ()) * (-(∑ j, b j * x j) / a) +
        ∑ j, W (Sum.inr i) (Sum.inr j) * x j) =
        -(∑ i, x i * W (Sum.inr i) (Sum.inl ())) * (∑ j, b j * x j) / a +
        ∑ i, ∑ j, x i * W (Sum.inr i) (Sum.inr j) * x j := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [show ∑ i : Fin q, x i * (W (Sum.inr i) (Sum.inl ()) * (-(∑ j, b j * x j) / a)) =
            (∑ i, x i * W (Sum.inr i) (Sum.inl ())) * (-(∑ j, b j * x j) / a) by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring]
        rw [show (∑ i : Fin q, (-∑ j, x j * W (Sum.inr j) (Sum.inl ())) * (b i * x i)) =
            (-∑ j, x j * W (Sum.inr j) (Sum.inl ())) * ∑ i, b i * x i by rw [Finset.mul_sum]]
        ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hs2 : -(∑ j, b j * x j) / a *
        (W (Sum.inl ()) (Sum.inl ()) * (-(∑ j, b j * x j) / a) +
          ∑ j, W (Sum.inr j) (Sum.inl ()) * x j) =
        W (Sum.inl ()) (Sum.inl ()) * (∑ j, b j * x j) ^ 2 / a ^ 2 -
        (∑ j, b j * x j) * (∑ j, x j * W (Sum.inr j) (Sum.inl ())) / a := by
      have : ∑ j, W (Sum.inr j) (Sum.inl ()) * x j = ∑ j, x j * W (Sum.inr j) (Sum.inl ()) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [this]; ring
    rw [hs1, hs2]
    have hrhs : ∑ i : Fin q, x i * ∑ j : Fin q,
        (W (Sum.inr i) (Sum.inr j) -
          (W (Sum.inr i) (Sum.inl ()) * b j + b i * W (Sum.inr j) (Sum.inl ())) / a +
          W (Sum.inl ()) (Sum.inl ()) * b i * b j / a ^ 2) * x j =
        ∑ i, ∑ j, x i * W (Sum.inr i) (Sum.inr j) * x j -
        2 * (∑ i, x i * W (Sum.inr i) (Sum.inl ())) * (∑ j, b j * x j) / a +
        W (Sum.inl ()) (Sum.inl ()) * (∑ j, b j * x j) ^ 2 / a ^ 2 := by
      have ha0 : ∑ i : Fin q, ∑ j : Fin q, x i * (W (Sum.inr i) (Sum.inr j) * x j) =
          ∑ i, ∑ j, x i * W (Sum.inr i) (Sum.inr j) * x j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have ha1 : ∑ i : Fin q, ∑ j : Fin q,
          x i * ((W (Sum.inr i) (Sum.inl ()) * b j + b i * W (Sum.inr j) (Sum.inl ())) / a * x j) =
          2 * (∑ i, x i * W (Sum.inr i) (Sum.inl ())) * (∑ j, b j * x j) / a := by
        have hsplit : ∑ i : Fin q, ∑ j : Fin q,
            x i * ((W (Sum.inr i) (Sum.inl ()) * b j + b i * W (Sum.inr j) (Sum.inl ())) / a * x j) =
            (∑ i, ∑ j, x i * W (Sum.inr i) (Sum.inl ()) * (b j * x j)) / a +
            (∑ i, ∑ j, (b i * x i) * (x j * W (Sum.inr j) (Sum.inl ()))) / a := by
          rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit]
        have hf1 : ∑ i : Fin q, ∑ j : Fin q, x i * W (Sum.inr i) (Sum.inl ()) * (b j * x j) =
            (∑ i, x i * W (Sum.inr i) (Sum.inl ())) * (∑ j, b j * x j) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        have hf2 : ∑ i : Fin q, ∑ j : Fin q, (b i * x i) * (x j * W (Sum.inr j) (Sum.inl ())) =
            (∑ i, b i * x i) * (∑ j, x j * W (Sum.inr j) (Sum.inl ())) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        rw [hf1, hf2]; ring
      have ha2 : ∑ i : Fin q, ∑ j : Fin q,
          x i * (W (Sum.inl ()) (Sum.inl ()) * b i * b j / a ^ 2 * x j) =
          W (Sum.inl ()) (Sum.inl ()) * (∑ j, b j * x j) ^ 2 / a ^ 2 := by
        have hsq : (∑ j : Fin q, b j * x j) ^ 2 =
            ∑ i : Fin q, ∑ j : Fin q, (b i * x i) * (b j * x j) := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        rw [hsq, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      calc ∑ i : Fin q, x i * ∑ j : Fin q,
              (W (Sum.inr i) (Sum.inr j) -
                (W (Sum.inr i) (Sum.inl ()) * b j + b i * W (Sum.inr j) (Sum.inl ())) / a +
                W (Sum.inl ()) (Sum.inl ()) * b i * b j / a ^ 2) * x j
          = ∑ i : Fin q, ∑ j : Fin q,
              (x i * (W (Sum.inr i) (Sum.inr j) * x j) -
                x i * ((W (Sum.inr i) (Sum.inl ()) * b j + b i * W (Sum.inr j) (Sum.inl ())) / a * x j) +
                x i * (W (Sum.inl ()) (Sum.inl ()) * b i * b j / a ^ 2 * x j)) :=
            Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin q, ∑ j : Fin q, x i * (W (Sum.inr i) (Sum.inr j) * x j)) -
            (∑ i : Fin q, ∑ j : Fin q, x i * ((W (Sum.inr i) (Sum.inl ()) * b j + b i * W (Sum.inr j) (Sum.inl ())) / a * x j)) +
            (∑ i : Fin q, ∑ j : Fin q, x i * (W (Sum.inl ()) (Sum.inl ()) * b i * b j / a ^ 2 * x j)) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := by rw [ha0, ha1, ha2]
    rw [hrhs]; ring
  rwa [← heq]

private lemma trace_scaleMatrix_inv_mul {q : ℕ} (a : ℝ) (ha : a ≠ 0) (b : Fin q → ℝ)
    (c : SymVec q) (W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ)
    (hW : W.IsSymm)
    (hS : (symmetricBlock (c - fun p => b p.1.1 * b p.1.2 / a)).PosDef) :
    Matrix.trace ((scaleMatrix a b c)⁻¹ * W) =
      W (Sum.inl ()) (Sum.inl ()) / a +
        Matrix.trace ((symmetricBlock (c - fun p => b p.1.1 * b p.1.2 / a))⁻¹ *
          reducedMatrix a b W) := by
  set S := symmetricBlock (c - fun p => b p.1.1 * b p.1.2 / a)
  have hSunit : IsUnit S.det := isUnit_iff_ne_zero.mpr (ne_of_gt hS.det_pos)
  have hDinv : (Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a) 0 0 S)⁻¹ =
      Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a⁻¹) 0 0 S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have ha1 : (Matrix.of fun (_ : Unit) (_ : Unit) => a) * (Matrix.of fun _ _ => a⁻¹) = 1 := by
      ext i j; simp [Matrix.mul_apply, mul_inv_cancel₀ ha]
    rw [ha1, Matrix.mul_nonsing_inv S hSunit, Matrix.fromBlocks_one]
  have hVinv : (scaleMatrix a b c)⁻¹ =
      (blockLinv a b)ᵀ * Matrix.fromBlocks (Matrix.of fun _ _ => a⁻¹) 0 0 S⁻¹ * blockLinv a b := by
    refine Matrix.inv_eq_right_inv ?_
    rw [scaleMatrix_factor a ha b c]
    have hT : (blockL a b)ᵀ * (blockLinv a b)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, blockLinv_mul_L, Matrix.transpose_one]
    have hDmul : Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a) 0 0 S *
        Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a⁻¹) 0 0 S⁻¹ = 1 := by
      rw [← hDinv]
      refine Matrix.mul_nonsing_inv _ ?_
      rw [Matrix.det_fromBlocks_zero₁₂]
      simp only [Matrix.det_unique, Matrix.of_apply, isUnit_iff_ne_zero]
      exact mul_ne_zero ha (ne_of_gt hS.det_pos)
    calc blockL a b * Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a) 0 0 S * (blockL a b)ᵀ *
          ((blockLinv a b)ᵀ * Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a⁻¹) 0 0 S⁻¹ * blockLinv a b)
        = blockL a b * Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a) 0 0 S *
            ((blockL a b)ᵀ * (blockLinv a b)ᵀ) *
            Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a⁻¹) 0 0 S⁻¹ * blockLinv a b := by
            simp only [Matrix.mul_assoc]
      _ = blockL a b * (Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a) 0 0 S *
            Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => a⁻¹) 0 0 S⁻¹) * blockLinv a b := by
            rw [hT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDmul, Matrix.mul_one, blockL_mul_inv]
  rw [hVinv, Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have hblk := blockLinv a b * W * (blockLinv a b)ᵀ
  have h11 : (blockLinv a b * W * (blockLinv a b)ᵀ) (Sum.inl ()) (Sum.inl ()) =
      W (Sum.inl ()) (Sum.inl ()) := by
    simp [blockLinv, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks]
  have h22 : ∀ i j : Fin q,
      (blockLinv a b * W * (blockLinv a b)ᵀ) (Sum.inr i) (Sum.inr j) =
        reducedMatrix a b W i j := by
    intro i j
    have hsym_j : W (Sum.inl ()) (Sum.inr j) = W (Sum.inr j) (Sum.inl ()) := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hW.eq (Sum.inr j)) (Sum.inl ())
    simp only [blockLinv, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
      Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply,
      Matrix.of_apply, reducedMatrix, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_zero, zero_add,
      show (default : Unit) = () from rfl, Finset.sum_const_zero, hsym_j]
    ring
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add]
  congr 1
  · have h11' : (blockLinv a b * W * (blockLinv a b)ᵀ) (Sum.inl ()) (Sum.inl ()) = W (Sum.inl ()) (Sum.inl ()) := h11
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.transpose_apply,
      show (default : Unit) = () from rfl, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at h11' ⊢
    rw [h11']; ring
  · simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have h22' := h22 i j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.transpose_apply,
      show (default : Unit) = () from rfl] at h22' ⊢
    rw [show _ = reducedMatrix a b W i j from h22', mul_comm]

-- Determinant of congruence H ↦ Aᵀ * H * A on SymVec q equals (det A)^(q + 1)
private def congMap {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) : SymVec q →ₗ[ℝ] SymVec q where
  toFun h p := (Aᵀ * symmetricBlock h * A) p.1.1 p.1.2
  map_add' h₁ h₂ := by
    ext p; simp [symmetricBlock_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r h := by
    ext p; simp [symmetricBlock_smul, Matrix.mul_smul, Matrix.smul_mul]

private lemma congMap_mul {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) :
    congMap (A * B) = (congMap B).comp (congMap A) := by
  refine LinearMap.ext fun h => funext fun p => ?_
  simp only [LinearMap.comp_apply, congMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hsym : (Aᵀ * symmetricBlock h * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (symmetricBlock_isSymm h).eq, Matrix.mul_assoc]
  rw [symmetricBlock_eq_of_isSymm hsym, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private lemma abs_det_congMap_diagonal {q : ℕ} (d : Fin q → ℝ) :
    |LinearMap.det (congMap (Matrix.diagonal d))| = |(Matrix.diagonal d).det| ^ (q + 1) := by
  let B := Pi.basisFun ℝ (BE q)
  rw [← LinearMap.det_toMatrix B]
  have hmat : LinearMap.toMatrix B B (congMap (Matrix.diagonal d)) =
      Matrix.diagonal (fun p : BE q => d p.1.1 * d p.1.2) := by
    ext p₁ p₂
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    simp only [congMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_transpose,
      Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ite_mul, zero_mul, mul_ite, mul_zero, symmetricBlock, Matrix.of_apply, Pi.single_apply,
      Matrix.diagonal_apply]
    by_cases h : p₁ = p₂
    · subst h; simp [p₁.2]
    · rw [if_neg h]
      by_cases hle : p₁.1.1 ≤ p₁.1.2
      · have hne' : (⟨(p₁.1.1, p₁.1.2), hle⟩ : BE q) ≠ p₂ := fun heq => h (Subtype.ext (congrArg Subtype.val heq))
        have h1 : (p₁.1.1, p₁.1.2) ≠ p₂.1 := fun heq => hne' (Subtype.ext heq)
        simp [h1, Pi.single_apply, hne']
        intro hlt; exact (not_lt_of_ge p₁.2 hlt).elim
      · exact (hle p₁.2).elim
  rw [hmat, Matrix.det_diagonal, Matrix.det_diagonal]
  have hprod : ∏ p : BE q, d p.1.1 * d p.1.2 = (∏ i : Fin q, d i) ^ (q + 1) := by
    rw [Finset.prod_mul_distrib]
    have hc1 : ∏ p : BE q, d p.1.1 = ∏ i : Fin q, d i ^ (q - i.val) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun p : BE q => p.1.1) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hconst : ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.1 = i), d p.1.1 =
          ∏ _p ∈ Finset.univ.filter (fun p : BE q => p.1.1 = i), d i :=
        Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [hconst, Finset.prod_const]
      congr 1
      have hcard : (Finset.univ.filter (fun p : BE q => p.1.1 = i)).card =
          (Finset.Ici i).card :=
        Finset.card_bij (fun p _ => p.1.2)
          (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact Finset.mem_Ici.mpr (hp ▸ p.2))
          (fun p₁ hp₁ p₂ hp₂ he => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            exact Subtype.ext (Prod.ext (hp₁.trans hp₂.symm) he))
          (fun j hj => ⟨⟨(i, j), Finset.mem_Ici.mp hj⟩, by simp, rfl⟩)
      rw [hcard, Fin.card_Ici]
    have hc2 : ∏ p : BE q, d p.1.2 = ∏ i : Fin q, d i ^ (i.val + 1) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun p : BE q => p.1.2) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hconst : ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.2 = i), d p.1.2 =
          ∏ _p ∈ Finset.univ.filter (fun p : BE q => p.1.2 = i), d i :=
        Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [hconst, Finset.prod_const]
      congr 1
      have hcard : (Finset.univ.filter (fun p : BE q => p.1.2 = i)).card =
          (Finset.Iic i).card :=
        Finset.card_bij (fun p _ => p.1.1)
          (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact Finset.mem_Iic.mpr (hp ▸ p.2))
          (fun p₁ hp₁ p₂ hp₂ he => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            exact Subtype.ext (Prod.ext he (hp₁.trans hp₂.symm)))
          (fun j hj => ⟨⟨(j, i), Finset.mem_Iic.mp hj⟩, by simp, rfl⟩)
      rw [hcard, Fin.card_Iic]
    rw [hc1, hc2, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, show q - i.val + (i.val + 1) = q + 1 by omega]
  rw [hprod, abs_pow]

private lemma abs_det_congMap_orth {q : ℕ} {Q : Matrix (Fin q) (Fin q) ℝ}
    (hQ : Q * Qᵀ = 1) :
    |LinearMap.det (congMap Q)| = 1 := by
  let w (p : BE q) : ℝ := if p.1.1 = p.1.2 then 1 else 2
  have htr : ∀ c d : SymVec q,
      ∑ p : BE q, w p * c p * d p = Matrix.trace (symmetricBlock c * symmetricBlock d) := by
    intro c d
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hsplit : ∑ i : Fin q, ∑ j : Fin q, symmetricBlock c i j * symmetricBlock d j i =
        ∑ p : BE q, (if p.1.1 = p.1.2 then 1 else 2) *
          symmetricBlock c p.1.1 p.1.2 * symmetricBlock d p.1.1 p.1.2 := by
      have hsub : ∀ i j : Fin q,
          symmetricBlock c i j * symmetricBlock d j i =
            symmetricBlock c i j * symmetricBlock d i j := fun i j => by
        rw [← congrFun (congrFun (symmetricBlock_isSymm d).eq j) i]; rfl
      simp_rw [hsub]
      rw [← Fintype.sum_prod_type']
      have hpart : (Finset.univ : Finset (Fin q × Fin q)) =
          Finset.univ.filter (fun ij => ij.1 ≤ ij.2) ∪
          Finset.univ.filter (fun ij => ij.2 < ij.1) := by
        ext ij; simp [le_or_gt]
      rw [hpart, Finset.sum_union (Finset.disjoint_left.mpr fun ij h1 h2 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact not_lt_of_ge h1 h2)]
      have hswap : ∑ ij ∈ Finset.univ.filter (fun ij : Fin q × Fin q => ij.2 < ij.1),
            symmetricBlock c ij.1 ij.2 * symmetricBlock d ij.1 ij.2 =
          ∑ ij ∈ Finset.univ.filter (fun ij : Fin q × Fin q => ij.1 < ij.2),
            symmetricBlock c ij.1 ij.2 * symmetricBlock d ij.1 ij.2 := by
        refine Finset.sum_bij (fun ij _ => (ij.2, ij.1))
          (fun ij hij => by simpa using hij)
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun ij hij => ⟨(ij.2, ij.1), by simpa using hij, rfl⟩)
          (fun ij _ => by
            have hc := congrFun (congrFun (symmetricBlock_isSymm c).eq ij.2) ij.1
            have hd := congrFun (congrFun (symmetricBlock_isSymm d).eq ij.2) ij.1
            simp only [Matrix.transpose_apply] at hc hd
            rw [hc, hd])
      rw [hswap]
      have hle_eq : ∑ ij ∈ Finset.univ.filter (fun ij : Fin q × Fin q => ij.1 ≤ ij.2),
            symmetricBlock c ij.1 ij.2 * symmetricBlock d ij.1 ij.2 =
          ∑ p : BE q, symmetricBlock c p.1.1 p.1.2 * symmetricBlock d p.1.1 p.1.2 :=
        Finset.sum_bij (fun ij hij => ⟨ij, (Finset.mem_filter.mp hij).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun p _ => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
          (fun _ _ => rfl)
      have hlt_eq : ∑ ij ∈ Finset.univ.filter (fun ij : Fin q × Fin q => ij.1 < ij.2),
            symmetricBlock c ij.1 ij.2 * symmetricBlock d ij.1 ij.2 =
          ∑ p : BE q, if p.1.1 = p.1.2 then 0 else
            symmetricBlock c p.1.1 p.1.2 * symmetricBlock d p.1.1 p.1.2 := by
        rw [show (∑ p : BE q, if p.1.1 = p.1.2 then 0 else symmetricBlock c p.1.1 p.1.2 * symmetricBlock d p.1.1 p.1.2) = ∑ p ∈ Finset.univ.filter (fun p : BE q => p.1.1 ≠ p.1.2), symmetricBlock c p.1.1 p.1.2 * symmetricBlock d p.1.1 p.1.2 by rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => by by_cases h : p.1.1 = p.1.2 <;> simp [h]]
        refine Finset.sum_bij (fun ij hij => ⟨ij, le_of_lt (Finset.mem_filter.mp hij).2⟩)
          (fun ij hij => by
            have := (Finset.mem_filter.mp hij).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt this⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun p hp => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_ne p.2 (Finset.mem_filter.mp hp).2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hle_eq, hlt_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hsplit]
    refine Finset.sum_congr rfl fun p _ => by simp only [w, symmetricBlock_apply_le]
  let B := Pi.basisFun ℝ (BE q)
  let M := LinearMap.toMatrix B B (congMap Q)
  let G : Matrix (BE q) (BE q) ℝ := Matrix.diagonal w
  have horth : Mᵀ * G * M = G := by
    ext p₁ p₂
    have hL : (Mᵀ * G * M) p₁ p₂ =
        ∑ p : BE q, w p * congMap Q (Pi.single p₁ (1 : ℝ)) p * congMap Q (Pi.single p₂ (1 : ℝ)) p := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, G, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [M, B, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
      change (congMap Q (Pi.single p₁ (1 : ℝ)) p) * w p * (congMap Q (Pi.single p₂ (1 : ℝ)) p) = _
      ring
    have hR : G p₁ p₂ = ∑ p : BE q, w p * (Pi.single p₁ (1 : ℝ) : SymVec q) p * (Pi.single p₂ (1 : ℝ) : SymVec q) p := by
      simp only [G, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single p₁]
      · by_cases h : p₁ = p₂
        · subst h; simp
        · simp [h, Pi.single_eq_of_ne h]
      · intro p _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR, htr, htr]
    have h1 : symmetricBlock (congMap Q (Pi.single p₁ (1 : ℝ) : SymVec q)) =
        Qᵀ * symmetricBlock (Pi.single p₁ (1 : ℝ) : SymVec q) * Q := by
      have hsym : (Qᵀ * symmetricBlock (Pi.single p₁ (1 : ℝ) : SymVec q) * Q).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          (symmetricBlock_isSymm _).eq]; simp only [Matrix.mul_assoc]
      exact symmetricBlock_eq_of_isSymm hsym
    have h2 : symmetricBlock (congMap Q (Pi.single p₂ (1 : ℝ) : SymVec q)) =
        Qᵀ * symmetricBlock (Pi.single p₂ (1 : ℝ) : SymVec q) * Q := by
      have hsym : (Qᵀ * symmetricBlock (Pi.single p₂ (1 : ℝ) : SymVec q) * Q).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          (symmetricBlock_isSymm _).eq]; simp only [Matrix.mul_assoc]
      exact symmetricBlock_eq_of_isSymm hsym
    rw [h1, h2]
    calc Matrix.trace (Qᵀ * symmetricBlock (Pi.single p₁ 1) * Q *
            (Qᵀ * symmetricBlock (Pi.single p₂ 1) * Q))
        = Matrix.trace (Qᵀ * symmetricBlock (Pi.single p₁ 1) * (Q * Qᵀ) *
            symmetricBlock (Pi.single p₂ 1) * Q) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Qᵀ * symmetricBlock (Pi.single p₁ 1) *
            symmetricBlock (Pi.single p₂ 1) * Q) := by rw [hQ, Matrix.mul_one]
      _ = Matrix.trace (Q * Qᵀ * (symmetricBlock (Pi.single p₁ 1) *
            symmetricBlock (Pi.single p₂ 1))) := by
            rw [Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (symmetricBlock (Pi.single p₁ 1) *
            symmetricBlock (Pi.single p₂ 1)) := by rw [hQ, Matrix.one_mul]
  have hdet := congrArg Matrix.det horth
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hGne : G.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact ne_of_gt (Finset.prod_pos fun p _ => by simp only [w]; split_ifs <;> norm_num)
  have hsq : M.det ^ 2 = 1 := by
    have : M.det ^ 2 * G.det = 1 * G.det := by linarith
    exact mul_right_cancel₀ hGne this
  rw [← LinearMap.det_toMatrix B]
  have : |M.det| ^ 2 = 1 := by rw [sq_abs, hsq]
  nlinarith [abs_nonneg M.det]

private lemma abs_det_congMap_posDef {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosDef) :
    |LinearMap.det (congMap A)| = A.det ^ (q + 1) := by
  have hH := hA.isHermitian
  let Q : Matrix (Fin q) (Fin q) ℝ := hH.eigenvectorUnitary
  let d : Fin q → ℝ := hH.eigenvalues
  have hspec : A = Q * Matrix.diagonal d * Qᵀ := by
    simpa [Q, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hQ1 : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hQ2 : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hdetA : A.det = (Matrix.diagonal d).det := by
    rw [hspec, Matrix.det_mul, Matrix.det_mul, mul_comm _ (Qᵀ).det, ← mul_assoc,
      ← Matrix.det_mul, hQ2, Matrix.det_one, one_mul]
  have hstep : |LinearMap.det (congMap A)| = |A.det| ^ (q + 1) := by
    calc |LinearMap.det (congMap A)|
        = |LinearMap.det (congMap (Q * Matrix.diagonal d * Qᵀ))| := by rw [← hspec]
      _ = |LinearMap.det (congMap Qᵀ)| * |LinearMap.det (congMap (Matrix.diagonal d))| *
            |LinearMap.det (congMap Q)| := by
          rw [congMap_mul, congMap_mul, LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul]
          ring
      _ = 1 * |(Matrix.diagonal d).det| ^ (q + 1) * 1 := by
          rw [abs_det_congMap_orth (by rw [Matrix.transpose_transpose]; exact hQ2),
            abs_det_congMap_diagonal, abs_det_congMap_orth hQ1]
      _ = |A.det| ^ (q + 1) := by rw [one_mul, mul_one, ← hdetA]
  rwa [abs_of_pos hA.det_pos] at hstep

private lemma det_of_isLowerTri {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hlow : ∀ i j : Fin m, i < j → M i j = 0) :
    M.det = ∏ i : Fin m, M i i := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp
  · intro σ _ hσ
    have hex : ∃ i : Fin m, i < σ i := by
      by_contra hall
      push_neg at hall
      have hsum : ∑ i : Fin m, (σ i).val = ∑ i : Fin m, i.val :=
        Equiv.sum_comp σ Fin.val
      have hle : ∀ i : Fin m, (σ i).val ≤ i.val := fun i => hall i
      have heq : ∀ i : Fin m, (σ i).val = i.val := fun i => by
        by_contra hne
        have hlt : (σ i).val < i.val := lt_of_le_of_ne (hle i) hne
        have := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
        omega
      exact hσ (Equiv.ext fun i => Fin.ext (heq i))
    rcases hex with ⟨i, hi⟩
    have hterm : ∏ j : Fin m, M (σ j) j = 0 := by
      have : ∃ j : Fin m, σ j < j := by
        by_contra hall2; push Not at hall2
        have hsum : ∑ j : Fin m, (σ j).val = ∑ j : Fin m, j.val := Equiv.sum_comp σ (fun k => k.val)
        have heq : ∀ j : Fin m, (σ j).val = j.val := fun j => by
          by_contra hne
          have hlt : j.val < (σ j).val := lt_of_le_of_ne (hall2 j) (Ne.symm hne)
          have hls := Finset.sum_lt_sum (s := Finset.univ) (f := fun k : Fin m => k.val)
            (g := fun k : Fin m => (σ k).val) (fun k _ => hall2 k) ⟨j, Finset.mem_univ j, hlt⟩
          omega
        exact hσ (Equiv.ext fun j => Fin.ext (heq j))
      rcases this with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (hlow _ _ hj)
    simp [hterm]
  · intro h; exact (h (Finset.mem_univ _)).elim

-- 1D Gaussian and Gamma lintegrals
private lemma lintegral_gaussian_real :
    ∫⁻ r : ℝ, ENNReal.ofReal (Real.exp (-r ^ 2)) ∂volume = ENNReal.ofReal (Real.sqrt Real.pi) := by
  have hint : Integrable (fun r : ℝ => Real.exp (-r ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun r => le_of_lt (Real.exp_pos _))]
  congr 1
  simpa using integral_gaussian (1 : ℝ)

private lemma lintegral_rpow_exp_neg_sq {z : ℝ} (hz : 0 < z) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * r ^ (2 * z - 1) * Real.exp (-r ^ 2)) ∂volume =
      ENNReal.ofReal (eulerGamma z) := by
  have hsq_eq :
      ∫⁻ u in Set.Ioi (0 : ℝ), gammaIntegrand z u ∂volume =
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal |2 * r| * gammaIntegrand z (r ^ 2) ∂volume := by
    have himg : (fun r : ℝ => r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext u; constructor
      · rintro ⟨r, hr, rfl⟩; exact sq_pos_of_pos (Set.mem_Ioi.mp hr)
      · intro hu; exact ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt (le_of_lt hu)⟩
    rw [← himg]
    have h := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      measurableSet_Ioi
      (f' := fun r => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * r))
      (fun r _ => by
        have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
          simpa [pow_one] using hasDerivAt_pow 2 r
        exact hd.hasFDerivAt.hasFDerivWithinAt)
      (fun r₁ hr₁ r₂ hr₂ he => by
        have h1 : 0 < r₁ := Set.mem_Ioi.mp hr₁
        have h2 : 0 < r₂ := Set.mem_Ioi.mp hr₂
        nlinarith)
      (gammaIntegrand z)
    rw [h, himg]
    refine setLIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun r _ => ?_
    have hdet : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * r)).det = 2 * r := by
      let b1 : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
      change LinearMap.det (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * r) : ℝ →ₗ[ℝ] ℝ) = 2 * r
      rw [← LinearMap.det_toMatrix b1, Matrix.det_unique]
      simp [b1, LinearMap.toMatrix_apply]
    rw [hdet]
  have hval : ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * r ^ (2 * z - 1) * Real.exp (-r ^ 2)) ∂volume =
      ∫⁻ u in Set.Ioi (0 : ℝ), gammaIntegrand z u ∂volume := by
    rw [hsq_eq]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hrpos : 0 < r := hr
    simp only [gammaIntegrand, abs_of_pos (by positivity : 0 < 2 * r),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r)]
    congr 1
    rw [show (r ^ 2) ^ (z - 1) = r ^ (2 * z - 2) by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul (le_of_lt hrpos)]; ring_nf]
    rw [show 2 * r * (r ^ (2 * z - 2) * Real.exp (-r ^ 2)) =
        2 * (r ^ (1 : ℝ) * r ^ (2 * z - 2)) * Real.exp (-r ^ 2) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hrpos, show (1 : ℝ) + (2 * z - 2) = 2 * z - 1 by ring]
  rw [hval]
  have heul_eq : ∫⁻ u in Set.Ioi (0 : ℝ), gammaIntegrand z u ∂volume =
      ENNReal.ofReal (Real.Gamma z) := by
    have hint : IntegrableOn (fun u : ℝ => u ^ (z - 1) * Real.exp (-u)) (Set.Ioi 0) volume := by
      have := Real.Gamma_eq_integral hz
      exact by
        by_contra hni
        have h0 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (z - 1) = 0 :=
          MeasureTheory.integral_undef (fun hi => hni (hi.congr (Filter.Eventually.of_forall fun u => mul_comm _ _)))
        have hg : Real.Gamma z = 0 := by rw [this, h0]
        exact ne_of_gt (Real.Gamma_pos_of_pos hz) hg
    have hre : ∫ u in Set.Ioi (0 : ℝ), u ^ (z - 1) * Real.exp (-u) = Real.Gamma z := by
      rw [Real.Gamma_eq_integral hz]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ => mul_comm _ _
    rw [← hre]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
        have : 0 < u := hu; positivity)).symm
  rw [heul_eq]
  unfold eulerGamma
  rw [← Real.volume_eq_stieltjes_id, heul_eq, ENNReal.toReal_ofReal (le_of_lt (Real.Gamma_pos_of_pos hz))]

private lemma eulerGamma_eq_Gamma {z : ℝ} (hz : 0 < z) : eulerGamma z = Real.Gamma z := by
  have h1 := lintegral_rpow_exp_neg_sq hz
  have heul_eq : ∫⁻ u in Set.Ioi (0 : ℝ), gammaIntegrand z u ∂volume =
      ENNReal.ofReal (Real.Gamma z) := by
    have hint : IntegrableOn (fun u : ℝ => u ^ (z - 1) * Real.exp (-u)) (Set.Ioi 0) volume := by
      by_contra hni
      have h0 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (z - 1) = 0 :=
        MeasureTheory.integral_undef (fun hi => hni (hi.congr (Filter.Eventually.of_forall fun u => mul_comm _ _)))
      exact ne_of_gt (Real.Gamma_pos_of_pos hz) (by rw [Real.Gamma_eq_integral hz, h0])
    have hre : ∫ u in Set.Ioi (0 : ℝ), u ^ (z - 1) * Real.exp (-u) = Real.Gamma z := by
      rw [Real.Gamma_eq_integral hz]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ => mul_comm _ _
    rw [← hre]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
        have : 0 < u := hu; positivity)).symm
  unfold eulerGamma
  rw [← Real.volume_eq_stieltjes_id, heul_eq, ENNReal.toReal_ofReal (le_of_lt (Real.Gamma_pos_of_pos hz))]

private lemma lintegral_rpow_exp_neg_sq_eq_top {z : ℝ} (hz : z ≤ 0) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * r ^ (2 * z - 1) * Real.exp (-r ^ 2)) ∂volume = ∞ := by
  have hge : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * Real.exp (-1) * r⁻¹) ∂volume ≤
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * r ^ (2 * z - 1) * Real.exp (-r ^ 2)) ∂volume := by
    refine (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_).trans
      (lintegral_mono_set (fun r hr => hr.1))
    refine ENNReal.ofReal_le_ofReal ?_
    have hr0 : 0 < r := hr.1
    have hr1 : r ≤ 1 := le_of_lt hr.2
    have hpow : r⁻¹ ≤ r ^ (2 * z - 1) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
    have hexp : Real.exp (-1) ≤ Real.exp (-r ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : 0 ≤ 2 * Real.exp (-1) := by positivity
    have h2 : 0 ≤ r ^ (2 * z - 1) := by positivity
    nlinarith
  have hinf : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r⁻¹) ∂volume = ∞ := by
    by_contra hne
    have hlt : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r⁻¹) ∂volume < ∞ := lt_top_iff_ne_top.mpr hne
    have hsum : ∀ n : ℕ, (n : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r⁻¹) ∂volume := by
      intro n
      have hsub : ⋃ k ∈ Finset.range n, Set.Ioo ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k) ⊆
          Set.Ioo (0 : ℝ) 1 := by
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨k, _, hxk⟩
        exact ⟨lt_trans (by positivity) hxk.1, lt_of_lt_of_le hxk.2 (pow_le_one₀ (by norm_num) (by norm_num))⟩
      have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ)
          (fun k => Set.Ioo ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) := by
        intro i _ j _ hij
        rw [Function.onFun, Set.disjoint_left]
        intro x hxi hxj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (i + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith [hxi.1, hxj.2]
        · have : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith [hxj.1, hxi.2]
      calc (n : ℝ≥0∞) * ENNReal.ofReal (1 / 2)
          = ∑ _k ∈ Finset.range n, ENNReal.ofReal (1 / 2) := by simp
        _ ≤ ∑ k ∈ Finset.range n,
              ∫⁻ r in Set.Ioo ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k),
                ENNReal.ofReal (r⁻¹) ∂volume := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hm : ∫⁻ r in Set.Ioo ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k),
                  ENNReal.ofReal (((1 / 2 : ℝ) ^ k)⁻¹) ∂volume ≤
                ∫⁻ r in Set.Ioo ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k),
                  ENNReal.ofReal (r⁻¹) ∂volume :=
                setLIntegral_mono' measurableSet_Ioo fun r hr =>
                  ENNReal.ofReal_le_ofReal (inv_anti₀ (lt_trans (by positivity) hr.1) (le_of_lt hr.2))
              refine le_trans ?_ hm
              rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hlen : (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) * (1 / 2 : ℝ) ^ k := by ring
              rw [hlen, show ((1 / 2 : ℝ) ^ k)⁻¹ * ((1 / 2) * (1 / 2 : ℝ) ^ k) = 1 / 2 by
                have : (1 / 2 : ℝ) ^ k ≠ 0 := by positivity
                field_simp]
        _ = ∫⁻ r in ⋃ k ∈ Finset.range n, Set.Ioo ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k),
              ENNReal.ofReal (r⁻¹) ∂volume :=
              (lintegral_biUnion_finset hdisj (fun _ _ => measurableSet_Ioo) _).symm
        _ ≤ ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r⁻¹) ∂volume := lintegral_mono_set hsub
    have hc : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
    have hnat : Filter.Tendsto (fun n : ℕ => (n : ℝ≥0∞)) Filter.atTop (nhds ∞) := by
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]
      intro x
      obtain ⟨n, hn⟩ := exists_nat_gt (x : ℝ)
      refine Filter.eventually_atTop.mpr ⟨n, fun m hm => ?_⟩
      have h1 : (x : ℝ) < (m : ℝ) := lt_of_lt_of_le hn (Nat.cast_le.mpr hm)
      exact_mod_cast h1
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ≥0∞) * ENNReal.ofReal (1 / 2))
        Filter.atTop (nhds ∞) := by
      simpa [ENNReal.top_mul (ne_of_gt hc)] using
        ENNReal.Tendsto.mul_const hnat (Or.inr (ENNReal.ofReal_ne_top (r := 1 / 2)))
    exact not_top_lt (lt_of_le_of_lt (le_of_tendsto ht (Filter.Eventually.of_forall hsum)) hlt)
  have hconst : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * Real.exp (-1) * r⁻¹) ∂volume = ∞ := by
    have : ∀ r, ENNReal.ofReal (2 * Real.exp (-1) * r⁻¹) =
        ENNReal.ofReal (2 * Real.exp (-1)) * ENNReal.ofReal (r⁻¹) := fun r =>
      ENNReal.ofReal_mul (by positivity)
    simp_rw [this]
    rw [lintegral_const_mul _ (by measurability), hinf,
      ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))]
  rw [hconst] at hge
  exact top_unique hge

-- Product-measure Tonelli on any Fintype
private lemma lintegral_pi_prod_fin : ∀ (n : ℕ) (g : Fin n → ℝ → ℝ≥0∞),
    (∀ i, Measurable (g i)) →
    ∫⁻ y : Fin n → ℝ, ∏ i : Fin n, g i (y i) ∂volume = ∏ i : Fin n, ∫⁻ r : ℝ, g i r ∂volume
  | 0, _, _ => by
    simp [show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_univ]
  | n + 1, g, hg => by
    let mp2 := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have h2 : ∫⁻ y : Fin (n + 1) → ℝ, ∏ j : Fin (n + 1), g j (y j) ∂volume =
        ∫⁻ p : ℝ × (Fin n → ℝ), g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) ∂(volume.prod volume) := by
      have hm := mp2.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measurableEmbedding
        (fun p : ℝ × (Fin n → ℝ) => g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j))
      rw [show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl] at hm
      rw [← hm]
      refine lintegral_congr fun y => ?_
      rw [Fin.prod_univ_succ]
      rfl
    have hprod_meas : Measurable (fun z : Fin n → ℝ => ∏ j : Fin n, g j.succ (z j)) :=
      Finset.measurable_prod _ fun j _ => (hg j.succ).comp (measurable_pi_apply j)
    have h3 : ∫⁻ p : ℝ × (Fin n → ℝ), g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) ∂(volume.prod volume) =
        (∫⁻ r : ℝ, g 0 r ∂volume) * ∫⁻ z : Fin n → ℝ, ∏ j : Fin n, g j.succ (z j) ∂volume :=
      lintegral_prod_mul (hg 0).aemeasurable hprod_meas.aemeasurable
    rw [h2, h3, lintegral_pi_prod_fin n (fun j => g j.succ) (fun j => hg j.succ), Fin.prod_univ_succ]

private lemma lintegral_pi_prod {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ι → ℝ, ∏ i : ι, f i (x i) ∂volume = ∏ i : ι, ∫⁻ r : ℝ, f i r ∂volume := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let mp := volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) e
  have h1 : ∫⁻ x : ι → ℝ, ∏ i : ι, f i (x i) ∂volume =
      ∫⁻ y : Fin (Fintype.card ι) → ℝ, ∏ j : Fin (Fintype.card ι), f (e.symm j) (y j) ∂volume := by
    have hm := mp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) e).measurableEmbedding
      (fun y : Fin (Fintype.card ι) → ℝ => ∏ j : Fin (Fintype.card ι), f (e.symm j) (y j))
    rw [← hm]
    refine lintegral_congr fun x => ?_
    rw [← Equiv.prod_comp e.symm (fun i => f i (x i))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, e]
  rw [h1, lintegral_pi_prod_fin _ (fun j => f (e.symm j)) (fun j => hf (e.symm j))]
  exact Equiv.prod_comp e.symm (fun i => ∫⁻ r : ℝ, f i r ∂volume)

-- Cholesky decomposition R ↦ Rᵀ * R on upper triangular matrices with positive diagonal
private def upperMat {q : ℕ} (R : SymVec q) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j => if h : i ≤ j then R ⟨(i, j), h⟩ else 0

private def cholMap {q : ℕ} (R : SymVec q) : SymVec q :=
  fun p => ((upperMat R)ᵀ * upperMat R) p.1.1 p.1.2

private def cholDom (q : ℕ) : Set (SymVec q) :=
  {R | ∀ i : Fin q, 0 < R ⟨(i, i), le_rfl⟩}

private lemma cholDom_isOpen (q : ℕ) : IsOpen (cholDom q) := by
  have : cholDom q = ⋂ i : Fin q, {R : SymVec q | 0 < R ⟨(i, i), le_rfl⟩} := by
    ext R; simp [cholDom]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply _)

private lemma upperMat_det {q : ℕ} (R : SymVec q) :
    (upperMat R).det = ∏ i : Fin q, R ⟨(i, i), le_rfl⟩ := by
  have hlow : (upperMat R)ᵀ.det = ∏ i : Fin q, (upperMat R)ᵀ i i :=
    det_of_isLowerTri _ fun i j hij => by
      simp [upperMat, not_le_of_gt hij]
  rw [← Matrix.det_transpose (upperMat R), hlow]
  refine Finset.prod_congr rfl fun i _ => by simp [upperMat]

private lemma cholMap_symm_eq {q : ℕ} (R : SymVec q) :
    symmetricBlock (cholMap R) = (upperMat R)ᵀ * upperMat R := by
  refine symmetricBlock_eq_of_isSymm ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma cholMap_posDef {q : ℕ} {R : SymVec q} (hR : R ∈ cholDom q) :
    (symmetricBlock (cholMap R)).PosDef := by
  rw [cholMap_symm_eq]
  have hdet : (upperMat R).det ≠ 0 := by
    rw [upperMat_det]; exact ne_of_gt (Finset.prod_pos fun i _ => hR i)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose], fun x hx => ?_⟩
  have hne : (upperMat R).mulVec x ≠ 0 := by
    intro h0; apply hx
    have hunit : IsUnit (upperMat R).det := isUnit_iff_ne_zero.mpr hdet
    calc x = (1 : Matrix (Fin q) (Fin q) ℝ).mulVec x := (Matrix.one_mulVec x).symm
      _ = ((upperMat R)⁻¹ * upperMat R).mulVec x := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (upperMat R)⁻¹.mulVec ((upperMat R).mulVec x) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by simp [h0]
  have heq : star x ⬝ᵥ ((upperMat R)ᵀ * upperMat R).mulVec x =
      ∑ i : Fin q, ((upperMat R).mulVec x i) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  rw [heq]
  have hpos : ∃ i : Fin q, (upperMat R).mulVec x i ≠ 0 := by
    by_contra h; push_neg at h; exact hne (funext h)
  rcases hpos with ⟨i, hi⟩
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private lemma cholMap_entry {q : ℕ} (R : SymVec q) (p : BE q) :
    cholMap R p =
      ∑ k : Fin q, if h : k ≤ p.1.1 then
        R ⟨(k, p.1.1), h⟩ * R ⟨(k, p.1.2), h.trans p.2⟩ else 0 := by
  simp only [cholMap, Matrix.mul_apply, Matrix.transpose_apply, upperMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k ≤ p.1.1
  · simp [h, h.trans p.2]
  · simp [h]

private lemma cholMap_injOn (q : ℕ) : Set.InjOn (cholMap (q := q)) (cholDom q) := by
  intro R₁ hR₁ R₂ hR₂ heq
  have hrow : ∀ m : ℕ, ∀ i : Fin q, i.val < m → ∀ j : Fin q, ∀ hij : i ≤ j,
      R₁ ⟨(i, j), hij⟩ = R₂ ⟨(i, j), hij⟩ := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi j hij
      by_cases hlt : i.val < m
      · exact ih i hlt j hij
      · have hival : i.val = m := by omega
        have hsum_eq : ∀ R : SymVec q,
            cholMap R ⟨(i, j), hij⟩ =
              (∑ k ∈ Finset.univ.filter (fun k : Fin q => k < i),
                if h : k ≤ i then R ⟨(k, i), h⟩ * R ⟨(k, j), h.trans hij⟩ else 0) +
              R ⟨(i, i), le_rfl⟩ * R ⟨(i, j), hij⟩ := by
          intro R
          rw [cholMap_entry]
          have huniv : (Finset.univ : Finset (Fin q)) =
              insert i (Finset.univ.filter (fun k : Fin q => k < i) ∪
                        Finset.univ.filter (fun k : Fin q => i < k)) := by
            ext k; rcases lt_trichotomy k i with hlt | heq | hgt
            · simp [hlt, ne_of_lt hlt]
            · simp [heq]
            · simp [hgt, ne_of_gt hgt]
          conv_lhs => rw [huniv]
          rw [Finset.sum_insert (by simp),
              Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact lt_asymm h1 h2)]
          have hgt : ∑ k ∈ Finset.univ.filter (fun k : Fin q => i < k),
              (if h : k ≤ i then R ⟨(k, i), h⟩ * R ⟨(k, j), h.trans hij⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun k hk => dif_neg (not_le_of_gt (Finset.mem_filter.mp hk).2)
          rw [hgt, add_zero, dif_pos le_rfl, add_comm]
        have hprev :
            (∑ k ∈ Finset.univ.filter (fun k : Fin q => k < i),
              if h : k ≤ i then R₁ ⟨(k, i), h⟩ * R₁ ⟨(k, j), h.trans hij⟩ else 0) =
            (∑ k ∈ Finset.univ.filter (fun k : Fin q => k < i),
              if h : k ≤ i then R₂ ⟨(k, i), h⟩ * R₂ ⟨(k, j), h.trans hij⟩ else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k < i := (Finset.mem_filter.mp hk).2
          have hkm : k.val < m := by omega
          simp only [dif_pos (le_of_lt hki)]
          rw [ih k hkm i (le_of_lt hki), ih k hkm j ((le_of_lt hki).trans hij)]
        have hc := congrFun heq ⟨(i, j), hij⟩
        rw [hsum_eq R₁, hsum_eq R₂, hprev] at hc
        have hmul : R₁ ⟨(i, i), le_rfl⟩ * R₁ ⟨(i, j), hij⟩ =
            R₂ ⟨(i, i), le_rfl⟩ * R₂ ⟨(i, j), hij⟩ := add_left_cancel hc
        have hdiag : R₁ ⟨(i, i), le_rfl⟩ = R₂ ⟨(i, i), le_rfl⟩ := by
          have hcd := congrFun heq ⟨(i, i), le_rfl⟩
          have hprevd :
              (∑ k ∈ Finset.univ.filter (fun k : Fin q => k < i),
                if h : k ≤ i then R₁ ⟨(k, i), h⟩ * R₁ ⟨(k, i), h⟩ else 0) =
              (∑ k ∈ Finset.univ.filter (fun k : Fin q => k < i),
                if h : k ≤ i then R₂ ⟨(k, i), h⟩ * R₂ ⟨(k, i), h⟩ else 0) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hki : k < i := (Finset.mem_filter.mp hk).2
            have hkm : k.val < m := by omega
            simp only [dif_pos (le_of_lt hki)]
            rw [ih k hkm i (le_of_lt hki)]
          have hcd' : cholMap R₁ ⟨(i, i), le_rfl⟩ = cholMap R₂ ⟨(i, i), le_rfl⟩ := hcd
          have hsum_d : ∀ R : SymVec q,
              cholMap R ⟨(i, i), le_rfl⟩ =
                (∑ k ∈ Finset.univ.filter (fun k : Fin q => k < i),
                  if h : k ≤ i then R ⟨(k, i), h⟩ * R ⟨(k, i), h⟩ else 0) +
                R ⟨(i, i), le_rfl⟩ * R ⟨(i, i), le_rfl⟩ := fun R => by
            rw [cholMap_entry]
            have huniv : (Finset.univ : Finset (Fin q)) =
                insert i (Finset.univ.filter (fun k : Fin q => k < i) ∪
                          Finset.univ.filter (fun k : Fin q => i < k)) := by
              ext k; rcases lt_trichotomy k i with hlt | heq | hgt
              · simp [hlt, ne_of_lt hlt]
              · simp [heq]
              · simp [hgt, ne_of_gt hgt]
            conv_lhs => rw [huniv]
            rw [Finset.sum_insert (by simp),
                Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact lt_asymm h1 h2)]
            have hgt : ∑ k ∈ Finset.univ.filter (fun k : Fin q => i < k),
                (if h : k ≤ i then R ⟨(k, i), h⟩ * R ⟨(k, i), h⟩ else 0) = 0 :=
              Finset.sum_eq_zero fun k hk => dif_neg (not_le_of_gt (Finset.mem_filter.mp hk).2)
            rw [hgt, add_zero, dif_pos le_rfl, add_comm]
          rw [hsum_d R₁, hsum_d R₂, hprevd] at hcd'
          have hsq : R₁ ⟨(i, i), le_rfl⟩ ^ 2 = R₂ ⟨(i, i), le_rfl⟩ ^ 2 := by
            simpa [sq] using add_left_cancel hcd'
          nlinarith [hR₁ i, hR₂ i]
        rw [hdiag] at hmul
        exact mul_left_cancel₀ (ne_of_gt (hR₂ i)) hmul
  funext ⟨⟨i, j⟩, hij⟩
  exact hrow q i i.isLt j hij

private lemma cholMap_image (q : ℕ) :
    cholMap '' cholDom q = {c : SymVec q | (symmetricBlock c).PosDef} := by
  ext c; constructor
  · rintro ⟨R, hR, rfl⟩; exact cholMap_posDef hR
  · intro hc
    induction q with
    | zero => exact ⟨fun p => p.1.1.elim0, fun i => i.elim0, funext fun p => p.1.1.elim0⟩
    | succ q ih =>
      set T := symmetricBlock c
      have h00 : 0 < T 0 0 := by
        have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hc).2 (x := Pi.single 0 1)
          (fun h => by have := congrFun h 0; norm_num at this)
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hp
      let r00 : ℝ := Real.sqrt (T 0 0)
      have hr00 : 0 < r00 := Real.sqrt_pos.mpr h00
      let v : Fin q → ℝ := fun j => T 0 j.succ / r00
      let c' : SymVec q := fun p => T p.1.1.succ p.1.2.succ - v p.1.1 * v p.1.2
      have hT'_pos : (symmetricBlock c').PosDef := by
        have hTsymm := symmetricBlock_isSymm c
        refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨symmetricBlock_isHermitian c', fun x hx => ?_⟩
        let z : Fin (q + 1) → ℝ := Fin.cons (-(∑ j : Fin q, v j * x j) / r00) x
        have hz : z ≠ 0 := fun h0 => hx (funext fun (j : Fin q) => by simpa [z] using congrFun h0 j.succ)
        have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hc).2 hz
        have heq : star z ⬝ᵥ T.mulVec z = star x ⬝ᵥ (symmetricBlock c').mulVec x := by
          have hsym_v : ∀ j : Fin q, T j.succ 0 = T 0 j.succ := fun j =>
            congrFun (congrFun hTsymm 0) j.succ
          have hsym_b : ∀ i j : Fin q, symmetricBlock c' i j = T i.succ j.succ - v i * v j := by
            intro i j; simp only [symmetricBlock, Matrix.of_apply, c']
            by_cases h : i ≤ j
            · simp [h]
            · simp only [dif_neg h]
              have hst := congrFun (congrFun hTsymm.eq j.succ) i.succ
              simp only [Matrix.transpose_apply] at hst
              simp only [T]; rw [← hst]; ring
          simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, z,
            Fin.cons_zero, Fin.cons_succ, hsym_v, hsym_b]
          have hsq0 : r00 ^ 2 = T 0 0 := Real.sq_sqrt (le_of_lt h00)
          have hTv : ∀ j : Fin q, T 0 j.succ = r00 * v j := fun j => by
            simp only [v]; exact (mul_div_cancel₀ _ hr00.ne').symm
          simp_rw [hTv]
          rw [show T 0 0 = r00 ^ 2 from hsq0.symm]
          have hL :
              -(∑ j, v j * x j) / r00 * (r00 ^ 2 * (-(∑ j, v j * x j) / r00) + ∑ j, r00 * v j * x j) +
                ∑ i, x i * (r00 * v i * (-(∑ j, v j * x j) / r00) + ∑ j, T i.succ j.succ * x j) =
              (∑ i, ∑ j, x i * T i.succ j.succ * x j) - (∑ j, v j * x j) ^ 2 := by
            have h1 : r00 ^ 2 * (-(∑ j, v j * x j) / r00) + ∑ j, r00 * v j * x j = 0 := by
              have : ∑ j, r00 * v j * x j = r00 * ∑ j, v j * x j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [this]; field_simp; ring
            rw [h1, mul_zero, zero_add]
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            have h2 : ∑ i, x i * (r00 * v i * (-(∑ j, v j * x j) / r00)) = -(∑ j, v j * x j) ^ 2 := by
              have : ∀ i, x i * (r00 * v i * (-(∑ j, v j * x j) / r00)) =
                  (v i * x i) * -(∑ j, v j * x j) := fun i => by field_simp
              simp_rw [this, ← Finset.sum_mul]; ring
            rw [h2]; ring
          have hR : ∑ i, x i * ∑ j, (T i.succ j.succ - v i * v j) * x j =
              (∑ i, ∑ j, x i * T i.succ j.succ * x j) - (∑ j, v j * x j) ^ 2 := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            · rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
          rw [hL, hR]
        rwa [← heq]
      rcases ih c' hT'_pos with ⟨R', hR', hR'eq⟩
      let R : SymVec (q + 1) := fun p =>
        Fin.cases (fun j _ => Fin.cases r00 (fun j' => v j') j)
          (fun i j hij =>
            Fin.cases (fun h => (not_le_of_gt (Fin.succ_pos i) h).elim)
              (fun j' h' => R' ⟨(i, j'), Fin.succ_le_succ_iff.mp h'⟩) j hij)
          p.1.1 p.1.2 p.2
      refine ⟨R, fun i => Fin.cases hr00 (fun i' => hR' i') i, ?_⟩
      funext ⟨⟨i, j⟩, hij⟩
      rw [cholMap_entry, Fin.sum_univ_succ]
      cases i using Fin.cases with
      | zero =>
        have htail : ∑ k : Fin q, (if h : k.succ ≤ (0 : Fin (q + 1)) then
            R ⟨(k.succ, 0), h⟩ * R ⟨(k.succ, j), h.trans hij⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [not_le_of_gt (Fin.succ_pos k)]
        rw [htail, add_zero]
        cases j using Fin.cases with
        | zero =>
          simp only [le_refl, dite_true, R, Fin.cases_zero, symmetricBlock_apply_le]
          exact Real.mul_self_sqrt (le_of_lt h00)
        | succ j' =>
          simp only [Fin.zero_le, dite_true, R, Fin.cases_zero, Fin.cases_succ,
            symmetricBlock_apply_le, v]
          exact mul_div_cancel₀ _ hr00.ne'
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact (not_le_of_gt (Fin.succ_pos i') hij).elim
        | succ j' =>
          have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
          have hc'eq := congrFun hR'eq ⟨(i', j'), hij'⟩
          have htail : ∑ k : Fin q, (if h : k.succ ≤ i'.succ then
              R ⟨(k.succ, i'.succ), h⟩ * R ⟨(k.succ, j'.succ), h.trans hij⟩ else 0) =
              cholMap R' ⟨(i', j'), hij'⟩ := by
            rw [cholMap_entry]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : k ≤ i'
            · simp [hk, Fin.succ_le_succ_iff.mpr hk, R]
            · simp [hk, show ¬ k.succ ≤ i'.succ from fun h => hk (Fin.succ_le_succ_iff.mp h)]
          rw [htail, hc'eq]
          simp only [Fin.zero_le, dite_true, R, Fin.cases_zero, Fin.cases_succ, c',
            symmetricBlock_apply_le]
          have : T i'.succ j'.succ = c ⟨(i'.succ, j'.succ), hij⟩ := symmetricBlock_apply_le c ⟨(i'.succ, j'.succ), hij⟩
          rw [this]; ring

private noncomputable def cholFDeriv {q : ℕ} (R : SymVec q) : SymVec q →L[ℝ] SymVec q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H p =>
        ∑ k : Fin q, if h : k ≤ p.1.1 then
          H ⟨(k, p.1.1), h⟩ * R ⟨(k, p.1.2), h.trans p.2⟩ +
            R ⟨(k, p.1.1), h⟩ * H ⟨(k, p.1.2), h.trans p.2⟩
        else 0
      map_add' := fun H₁ H₂ => by
        funext p; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      map_smul' := fun r H => by
        funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring }

private lemma cholMap_hasFDerivAt {q : ℕ} (R : SymVec q) :
    HasFDerivAt (cholMap (q := q)) (cholFDeriv R) R := by
  have hpi : cholFDeriv R = ContinuousLinearMap.pi fun p : BE q =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BE q => ℝ) p).comp (cholFDeriv R) := by
    apply ContinuousLinearMap.ext; intro H; funext p; rfl
  rw [hpi, hasFDerivAt_pi]
  intro p
  have hfn : (fun X : SymVec q => cholMap X p) =
      fun X => ∑ k : Fin q, if h : k ≤ p.1.1 then
        X ⟨(k, p.1.1), h⟩ * X ⟨(k, p.1.2), h.trans p.2⟩ else 0 :=
    funext fun X => cholMap_entry X p
  rw [hfn]
  have hterm : ∀ k : Fin q, HasFDerivAt
      (fun X : SymVec q => if h : k ≤ p.1.1 then
        X ⟨(k, p.1.1), h⟩ * X ⟨(k, p.1.2), h.trans p.2⟩ else 0)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun H => if h : k ≤ p.1.1 then
            H ⟨(k, p.1.1), h⟩ * R ⟨(k, p.1.2), h.trans p.2⟩ +
              R ⟨(k, p.1.1), h⟩ * H ⟨(k, p.1.2), h.trans p.2⟩
          else 0
           map_add' := fun H₁ H₂ => by by_cases h : k ≤ p.1.1 <;> simp [h] <;> ring
           map_smul' := fun (r : ℝ) (H : SymVec q) => by
             by_cases h : k ≤ p.1.1 <;> simp [h, Pi.smul_apply, smul_eq_mul] <;> ring } : SymVec q →ₗ[ℝ] ℝ)) R := by
    intro k
    by_cases h : k ≤ p.1.1
    · simp only [dif_pos h]
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BE q => ℝ) ⟨(k, p.1.1), h⟩).hasFDerivAt (x := R)
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BE q => ℝ) ⟨(k, p.1.2), h.trans p.2⟩).hasFDerivAt (x := R)
      refine (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun H => ?_)
      simp only [dif_pos h, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, smul_eq_mul]
      ring
    · simp only [dif_neg h]
      refine (hasFDerivAt_const (0 : ℝ) R).congr_fderiv (ContinuousLinearMap.ext fun H => ?_)
      simp [h]
  refine (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm k).congr_fderiv (ContinuousLinearMap.ext fun H => ?_)
  simp [cholFDeriv, _root_.sum_apply]

private lemma cholFDeriv_abs_det {q : ℕ} {R : SymVec q} (hR : R ∈ cholDom q) :
    |(cholFDeriv R : SymVec q →ₗ[ℝ] SymVec q).det| =
      (2 : ℝ) ^ q * ∏ i : Fin q, R ⟨(i, i), le_rfl⟩ ^ (q - i.val) := by
  let m := Fintype.card (BE q)
  let ord (p : BE q) : ℕ := p.1.1.val * q + p.1.2.val
  have hord_inj : Function.Injective ord := by
    intro p₁ p₂ h
    simp only [ord] at h
    have h1 := p₁.1.2.isLt; have h2 := p₂.1.2.isLt
    have hi : p₁.1.1.val = p₂.1.1.val := by nlinarith
    have hj : p₁.1.2.val = p₂.1.2.val := by rw [hi] at h; omega
    exact Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hj))
  -- Build order-preserving equiv Fin m ≃ BE q via sorting image in ℕ
  let imgs : Finset ℕ := Finset.univ.image ord
  let ls : List ℕ := imgs.sort (· ≤ ·)
  have hls_len : ls.length = m := by
    simp [ls, imgs, m, Finset.card_image_of_injective _ hord_inj]
  have hmem_imgs : ∀ i : Fin m, ls.get (i.cast hls_len.symm) ∈ imgs := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
  let f : Fin m → BE q := fun i => Classical.choose (Finset.mem_image.mp (hmem_imgs i))
  have hf_ord : ∀ i : Fin m, ord (f i) = ls.get (i.cast hls_len.symm) := fun i =>
    (Classical.choose_spec (Finset.mem_image.mp (hmem_imgs i))).2
  have hf_inj : Function.Injective f := by
    intro i j hij
    have he : ls.get (i.cast hls_len.symm) = ls.get (j.cast hls_len.symm) := by
      rw [← hf_ord i, ← hf_ord j, hij]
    have hnd : ls.Nodup := Finset.sort_nodup _ _
    have hv : (i.cast hls_len.symm).val = (j.cast hls_len.symm).val :=
      congrArg Fin.val (hnd.get_inj_iff.mp he)
    exact Fin.ext hv
  have hf_surj : Function.Surjective f := by
    intro p
    have hm : ord p ∈ ls := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hm
    refine ⟨k.cast hls_len, hord_inj ?_⟩
    rw [hf_ord]; simpa using hk
  let e : Fin m ≃ BE q := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hmono : ∀ i j : Fin m, i < j → ord (e i) < ord (e j) := by
    intro i j hij
    have hsort : ls.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hle : ord (e i) ≤ ord (e j) := by
      change ord (f i) ≤ ord (f j); rw [hf_ord i, hf_ord j]
      exact List.pairwise_iff_get.mp hsort (i.cast hls_len.symm) (j.cast hls_len.symm) hij
    exact lt_of_le_of_ne hle (fun he => ne_of_lt hij (e.injective (hord_inj he)))
  let B : Module.Basis (Fin m) ℝ (SymVec q) := (Pi.basisFun ℝ (BE q)).reindex e.symm
  rw [← LinearMap.det_toMatrix B]
  let M := LinearMap.toMatrix B B (cholFDeriv R : SymVec q →ₗ[ℝ] SymVec q)
  have hlow : ∀ i j : Fin m, i < j → M i j = 0 := by
    intro i j hij
    have ho : ord (e i) < ord (e j) := hmono i j hij
    have hMeq : M i j = (cholFDeriv R (Pi.single (e j) (1 : ℝ))) (e i) := by
      simp [M, LinearMap.toMatrix_apply, B, Module.Basis.reindex_apply, Module.Basis.repr_reindex,
        Pi.basisFun_apply, Pi.basisFun_repr]
    rw [hMeq]
    simp only [cholFDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ≤ (e i).1.1
    · simp only [dif_pos hk]
      have hne1 : (⟨(k, (e i).1.1), hk⟩ : BE q) ≠ e j := by
        intro heq; have h1 : ord ⟨(k, (e i).1.1), hk⟩ = ord (e j) := congrArg ord heq
        simp only [ord] at h1 ho
        have : k.val ≤ (e i).1.1.val := hk
        have : (e i).1.1.val ≤ (e i).1.2.val := (e i).2
        nlinarith
      have hne2 : (⟨(k, (e i).1.2), hk.trans (e i).2⟩ : BE q) ≠ e j := by
        intro heq; have h1 : ord ⟨(k, (e i).1.2), hk.trans (e i).2⟩ = ord (e j) := congrArg ord heq
        simp only [ord] at h1 ho
        have : k.val ≤ (e i).1.1.val := hk
        nlinarith
      simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    · simp [hk]
  have hdiag : ∀ i : Fin m,
      M i i = (if (e i).1.1 = (e i).1.2 then 2 else 1) * R ⟨((e i).1.1, (e i).1.1), le_rfl⟩ := by
    intro i
    have hMeq : M i i = (cholFDeriv R (Pi.single (e i) (1 : ℝ))) (e i) := by
      simp [M, LinearMap.toMatrix_apply, B, Module.Basis.reindex_apply, Module.Basis.repr_reindex,
        Pi.basisFun_apply, Pi.basisFun_repr]
    rw [hMeq]
    simp only [cholFDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (e i).1.1]
    · simp only [le_refl, dite_true]
      by_cases he : (e i).1.1 = (e i).1.2
      · have h1 : (⟨((e i).1.1, (e i).1.1), le_rfl⟩ : BE q) = e i :=
          Subtype.ext (Prod.ext rfl he)
        have h2 : (⟨((e i).1.1, (e i).1.2), (e i).2⟩ : BE q) = e i := rfl
        rw [if_pos he, h1, h2, Pi.single_eq_same]; ring
      · have h1 : (⟨((e i).1.1, (e i).1.1), le_rfl⟩ : BE q) ≠ e i := fun hx =>
          he (congrArg (fun p : BE q => p.1.2) hx)
        have h2 : (⟨((e i).1.1, (e i).1.2), (e i).2⟩ : BE q) = e i := rfl
        rw [if_neg he, h2, Pi.single_eq_of_ne h1, Pi.single_eq_same]; ring
    · intro k _ hki
      by_cases hk : k ≤ (e i).1.1
      · simp only [dif_pos hk]
        have hne1 : (⟨(k, (e i).1.1), hk⟩ : BE q) ≠ e i := fun hx => hki (congrArg (fun p : BE q => p.1.1) hx)
        have hne2 : (⟨(k, (e i).1.2), hk.trans (e i).2⟩ : BE q) ≠ e i := fun hx => hki (congrArg (fun p : BE q => p.1.1) hx)
        simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
      · simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [det_of_isLowerTri M hlow]
  have hprod : ∏ i : Fin m, M i i =
      ∏ p : BE q, (if p.1.1 = p.1.2 then 2 else 1) * R ⟨(p.1.1, p.1.1), le_rfl⟩ := by
    rw [← Equiv.prod_comp e]; exact Finset.prod_congr rfl fun i _ => hdiag i
  rw [hprod, Finset.prod_mul_distrib]
  have h2 : ∏ p : BE q, (if p.1.1 = p.1.2 then (2 : ℝ) else 1) = (2 : ℝ) ^ q := by
    rw [← Finset.prod_filter]
    have hc : (Finset.univ.filter fun p : BE q => p.1.1 = p.1.2).card = q :=
      (Finset.card_bij (fun p _ => p.1.1)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ he => by
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          exact Subtype.ext (Prod.ext he (h1.symm.trans (he.trans h2))))
        (fun i _ => ⟨⟨(i, i), le_rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans
        (Finset.card_fin q)
    simp [Finset.prod_const, hc]
  have hRprod : ∏ p : BE q, R ⟨(p.1.1, p.1.1), le_rfl⟩ =
      ∏ i : Fin q, R ⟨(i, i), le_rfl⟩ ^ (q - i.val) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun p : BE q => p.1.1) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : (Finset.univ.filter fun p : BE q => p.1.1 = i).card = q - i.val := by
      rw [← Fin.card_Ici i]
      exact Finset.card_bij (fun p _ => p.1.2)
        (fun p hp => Finset.mem_Ici.mpr ((Finset.mem_filter.mp hp).2 ▸ p.2))
        (fun p₁ hp₁ p₂ hp₂ he =>
          Subtype.ext (Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) he))
        (fun j hj => ⟨⟨(i, j), Finset.mem_Ici.mp hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    rw [Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
      Finset.prod_const, hc]
  rw [h2, hRprod, abs_of_pos (mul_pos (by positivity) (Finset.prod_pos fun i _ => pow_pos (hR i) _))]

-- Multivariate Gamma integral on {T.PosDef} in BlockEntries q coordinates
private lemma matrix_gamma_integral (q : ℕ) {α : ℝ} (hα : ((q : ℝ) - 1) / 2 < α) :
    ∫⁻ c in {c : SymVec q | (symmetricBlock c).PosDef},
      ENNReal.ofReal ((symmetricBlock c).det ^ (α - ((q : ℝ) + 1) / 2) *
        Real.exp (-Matrix.trace (symmetricBlock c))) ∂volume =
    ENNReal.ofReal (multiGamma q α) := by
  rw [← cholMap_image q, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (cholDom_isOpen q).measurableSet
    (fun R _ => (cholMap_hasFDerivAt R).hasFDerivWithinAt)
    (cholMap_injOn q)]
  have hcongr :
      ∫⁻ R in cholDom q,
        ENNReal.ofReal |(cholFDeriv R).det| *
          ENNReal.ofReal ((symmetricBlock (cholMap R)).det ^ (α - ((q : ℝ) + 1) / 2) *
            Real.exp (-Matrix.trace (symmetricBlock (cholMap R)))) ∂volume =
      ∫⁻ R : SymVec q,
        ∏ p : BE q,
          (if p.1.1 = p.1.2 then
            Set.indicator (Set.Ioi (0 : ℝ))
              (fun r => ENNReal.ofReal (2 * r ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) * Real.exp (-r ^ 2)))
              (R p)
          else
            ENNReal.ofReal (Real.exp (-(R p) ^ 2))) ∂volume := by
    rw [← lintegral_indicator (cholDom_isOpen q).measurableSet]
    refine lintegral_congr fun R => ?_
    by_cases hR : R ∈ cholDom q
    · rw [Set.indicator_of_mem hR, cholFDeriv_abs_det hR, cholMap_symm_eq]
      have hdet_eq : ((upperMat R)ᵀ * upperMat R).det = ∏ i : Fin q, R ⟨(i, i), le_rfl⟩ ^ 2 := by
        rw [Matrix.det_mul, Matrix.det_transpose, upperMat_det, ← sq, ← Finset.prod_pow]
      have htr_eq : Matrix.trace ((upperMat R)ᵀ * upperMat R) = ∑ p : BE q, (R p) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          upperMat, Matrix.of_apply]
        rw [← Fintype.sum_prod_type']
        have hpart : ∀ ij : Fin q × Fin q,
            (if h : ij.2 ≤ ij.1 then R ⟨(ij.2, ij.1), h⟩ else 0) *
            (if h : ij.2 ≤ ij.1 then R ⟨(ij.2, ij.1), h⟩ else 0) =
            if h : ij.2 ≤ ij.1 then (R ⟨(ij.2, ij.1), h⟩) ^ 2 else 0 := fun ij => by
          split_ifs <;> ring
        simp_rw [hpart]
        rw [show ∑ ij : Fin q × Fin q, (if h : ij.2 ≤ ij.1 then (R ⟨(ij.2, ij.1), h⟩) ^ 2 else 0) =
            ∑ ij ∈ Finset.univ.filter (fun ij : Fin q × Fin q => ij.2 ≤ ij.1),
              if h : ij.2 ≤ ij.1 then (R ⟨(ij.2, ij.1), h⟩) ^ 2 else 0 by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ij _ => by by_cases h : ij.2 ≤ ij.1 <;> simp [h]]
        refine Finset.sum_bij (fun ij hij => ⟨(ij.2, ij.1), (Finset.mem_filter.mp hij).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ he => Prod.ext (congrArg (fun p : BE q => p.1.2) he)
            (congrArg (fun p : BE q => p.1.1) he))
          (fun p _ => ⟨(p.1.2, p.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
          (fun ij hij => by simp [(Finset.mem_filter.mp hij).2])
      have hrhs_eq :
          ∏ p : BE q, (if p.1.1 = p.1.2 then
            Set.indicator (Set.Ioi (0 : ℝ))
              (fun r => ENNReal.ofReal (2 * r ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) * Real.exp (-r ^ 2)))
              (R p)
          else ENNReal.ofReal (Real.exp (-(R p) ^ 2))) =
          ENNReal.ofReal ((2 : ℝ) ^ q *
            (∏ i : Fin q, R ⟨(i, i), le_rfl⟩ ^ (2 * (α - (i.val : ℝ) / 2) - 1)) *
            Real.exp (-∑ p : BE q, (R p) ^ 2)) := by
        have hdiag_eq : ∀ p : BE q, p.1.1 = p.1.2 →
            Set.indicator (Set.Ioi (0 : ℝ))
              (fun r => ENNReal.ofReal (2 * r ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) * Real.exp (-r ^ 2)))
              (R p) =
            ENNReal.ofReal (2 * R ⟨(p.1.1, p.1.1), le_rfl⟩ ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1)) *
              ENNReal.ofReal (Real.exp (-(R p) ^ 2)) := by
          intro p hp
          have hp_eq : p = ⟨(p.1.1, p.1.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl hp.symm)
          rw [Set.indicator_of_mem (hp_eq ▸ hR p.1.1), hp_eq,
            ← ENNReal.ofReal_mul (by have := hR p.1.1; positivity)]
        have hsplit : ∀ p : BE q,
            (if p.1.1 = p.1.2 then
              Set.indicator (Set.Ioi (0 : ℝ))
                (fun r => ENNReal.ofReal (2 * r ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) * Real.exp (-r ^ 2)))
                (R p)
            else ENNReal.ofReal (Real.exp (-(R p) ^ 2))) =
            (if p.1.1 = p.1.2 then
              ENNReal.ofReal (2 * R ⟨(p.1.1, p.1.1), le_rfl⟩ ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1))
            else 1) * ENNReal.ofReal (Real.exp (-(R p) ^ 2)) := by
          intro p; split_ifs with hp
          · exact hdiag_eq p hp
          · simp
        simp_rw [hsplit, Finset.prod_mul_distrib]
        rw [show ∏ p : BE q, ENNReal.ofReal (Real.exp (-(R p) ^ 2)) =
            ENNReal.ofReal (Real.exp (-∑ p : BE q, (R p) ^ 2)) by
          rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)),
            ← Real.exp_sum, Finset.sum_neg_distrib]]
        rw [← Finset.prod_filter]
        have hf_eq : ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.1 = p.1.2),
              ENNReal.ofReal (2 * R ⟨(p.1.1, p.1.1), le_rfl⟩ ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1)) =
            ∏ i : Fin q,
              ENNReal.ofReal (2 * R ⟨(i, i), le_rfl⟩ ^ (2 * (α - (i.val : ℝ) / 2) - 1)) :=
          Finset.prod_bij (fun p _ => p.1.1)
            (fun _ _ => Finset.mem_univ _)
            (fun p₁ hp₁ p₂ hp₂ he => Subtype.ext (Prod.ext he
              ((Finset.mem_filter.mp hp₁).2.symm.trans (he.trans (Finset.mem_filter.mp hp₂).2))))
            (fun i _ => ⟨⟨(i, i), le_rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
            (fun _ _ => rfl)
        have hnn_term : ∀ i : Fin q, 0 ≤ 2 * R ⟨(i, i), le_rfl⟩ ^ (2 * (α - (i.val : ℝ) / 2) - 1) :=
          fun i => by have := hR i; positivity
        have hnn_pow : 0 ≤ (2 : ℝ) ^ q * ∏ i : Fin q, R ⟨(i, i), le_rfl⟩ ^ (2 * (α - (i.val : ℝ) / 2) - 1) :=
          mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => by have := hR i; positivity)
        rw [hf_eq, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hnn_term i),
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
          ← ENNReal.ofReal_mul hnn_pow]
      rw [hrhs_eq, ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hR i)) _))]
      congr 1
      rw [hdet_eq, htr_eq, ← Real.finset_prod_rpow _ _ (fun i _ => sq_nonneg _)]
      rw [show (2 : ℝ) ^ q * (∏ i : Fin q, R ⟨(i, i), le_rfl⟩ ^ (q - i.val)) *
          ((∏ i : Fin q, (R ⟨(i, i), le_rfl⟩ ^ 2) ^ (α - ((q : ℝ) + 1) / 2)) *
            Real.exp (-∑ p : BE q, (R p) ^ 2)) =
          (2 : ℝ) ^ q *
            (∏ i : Fin q, (R ⟨(i, i), le_rfl⟩ ^ (q - i.val) *
              (R ⟨(i, i), le_rfl⟩ ^ 2) ^ (α - ((q : ℝ) + 1) / 2))) *
            Real.exp (-∑ p : BE q, (R p) ^ 2) by
        rw [Finset.prod_mul_distrib]; ring]
      congr 2
      refine Finset.prod_congr rfl fun i _ => ?_
      have hri : 0 < R ⟨(i, i), le_rfl⟩ := hR i
      rw [← Real.rpow_natCast (R ⟨(i, i), le_rfl⟩) (q - i.val),
        ← Real.rpow_natCast (R ⟨(i, i), le_rfl⟩) 2,
        ← Real.rpow_mul (le_of_lt hri), ← Real.rpow_add hri]
      congr 1
      have hsub : ((q - i.val : ℕ) : ℝ) = (q : ℝ) - (i.val : ℝ) := Nat.cast_sub (le_of_lt i.isLt)
      rw [hsub]; push_cast; ring
    · rw [Set.indicator_of_notMem hR]
      simp only [cholDom, Set.mem_setOf_eq, not_forall, not_lt] at hR
      rcases hR with ⟨i, hi⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨(i, i), le_rfl⟩ : BE q)) ?_
      simp only [dite_true, ite_true]
      exact Set.indicator_of_notMem (not_lt_of_ge hi) _
  let g : BE q → ℝ → ℝ≥0∞ := fun p r =>
    if p.1.1 = p.1.2 then
      Set.indicator (Set.Ioi (0 : ℝ))
        (fun r => ENNReal.ofReal (2 * r ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) * Real.exp (-r ^ 2))) r
    else ENNReal.ofReal (Real.exp (-r ^ 2))
  have hpi := lintegral_pi_prod g fun p => by
    show Measurable (g p)
    simp only [g]
    split_ifs
    · exact Measurable.indicator (by measurability) measurableSet_Ioi
    · measurability
  rw [hcongr]
  change (∫⁻ R : BE q → ℝ, ∏ p : BE q, g p (R p) ∂volume) = _
  rw [hpi]
  have hpart : (Finset.univ : Finset (BE q)) =
      Finset.univ.filter (fun p : BE q => p.1.1 = p.1.2) ∪
      Finset.univ.filter (fun p : BE q => p.1.1 ≠ p.1.2) := by
    ext p; by_cases hp : p.1.1 = p.1.2 <;> simp [hp]
  have hdisj : Disjoint (Finset.univ.filter (fun p : BE q => p.1.1 = p.1.2))
      (Finset.univ.filter (fun p : BE q => p.1.1 ≠ p.1.2)) :=
    Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hpart, Finset.prod_union hdisj]
  have hdiag :
      ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.1 = p.1.2),
        ∫⁻ r : ℝ, g p r ∂volume =
      ENNReal.ofReal (∏ i : Fin q, eulerGamma (α - (i.val : ℝ) / 2)) := by
    have hbij : ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.1 = p.1.2),
        ∫⁻ r : ℝ, g p r ∂volume =
        ∏ i : Fin q, ENNReal.ofReal (eulerGamma (α - (i.val : ℝ) / 2)) :=
      Finset.prod_bij (fun p _ => p.1.1)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ he => Subtype.ext (Prod.ext he
          ((Finset.mem_filter.mp hp₁).2.symm.trans (he.trans (Finset.mem_filter.mp hp₂).2))))
        (fun i _ => ⟨⟨(i, i), le_rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun p hp => by
          have he := (Finset.mem_filter.mp hp).2
          rw [show g p = fun r => Set.indicator (Set.Ioi (0 : ℝ))
              (fun r => ENNReal.ofReal (2 * r ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) * Real.exp (-r ^ 2))) r from
            funext fun r => by simp only [g, if_pos he], lintegral_indicator measurableSet_Ioi]
          have hz : 0 < α - (p.1.1.val : ℝ) / 2 := by
            have : (p.1.1.val : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : p.1.1.val + 1 ≤ q)
            linarith
          exact lintegral_rpow_exp_neg_sq hz)
    rw [hbij, ← ENNReal.ofReal_prod_of_nonneg fun i _ => by
      have hz : 0 < α - (i.val : ℝ) / 2 := by
        have : (i.val : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : i.val + 1 ≤ q)
        linarith
      rw [eulerGamma_eq_Gamma hz]; exact le_of_lt (Real.Gamma_pos_of_pos hz)]
  have hoff :
      ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.1 ≠ p.1.2),
        ∫⁻ r : ℝ, g p r ∂volume =
      ENNReal.ofReal (Real.pi ^ ((q : ℝ) * ((q : ℝ) - 1) / 4)) := by
    have hval : ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.1 ≠ p.1.2),
        ∫⁻ r : ℝ, g p r ∂volume =
        ENNReal.ofReal (Real.sqrt Real.pi) ^
          (Finset.univ.filter (fun p : BE q => p.1.1 ≠ p.1.2)).card := by
      rw [Finset.prod_congr rfl fun p hp =>
        show (∫⁻ r : ℝ, g p r ∂volume) = ENNReal.ofReal (Real.sqrt Real.pi) by
          simp only [g, if_neg (Finset.mem_filter.mp hp).2]
          exact lintegral_gaussian_real, Finset.prod_const]
    have hcard_off : 2 * (Finset.univ.filter fun p : BE q => p.1.1 ≠ p.1.2).card = q * (q - 1) := by
      let Slt : Finset (Fin q × Fin q) := Finset.univ.filter fun ij => ij.1 < ij.2
      let Sgt : Finset (Fin q × Fin q) := Finset.univ.filter fun ij => ij.2 < ij.1
      let Seq : Finset (Fin q × Fin q) := Finset.univ.filter fun ij => ij.1 = ij.2
      have hlt_eq : Slt.card = (Finset.univ.filter fun p : BE q => p.1.1 ≠ p.1.2).card :=
        Finset.card_bij (fun ij hij => ⟨ij, le_of_lt (Finset.mem_filter.mp hij).2⟩)
          (fun _ hij => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt (Finset.mem_filter.mp hij).2⟩)
          (fun _ _ _ _ he => congrArg Subtype.val he)
          (fun p hp => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_ne p.2 (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      have hgt_eq : Sgt.card = Slt.card :=
        Finset.card_bij (fun ij _ => (ij.2, ij.1))
          (fun _ hij => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩)
          (fun _ _ _ _ he => Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
          (fun ij hij => ⟨(ij.2, ij.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩, rfl⟩)
      have heq_card : Seq.card = q :=
        (Finset.card_bij (fun ij _ => ij.1)
          (fun _ _ => Finset.mem_univ _)
          (fun _ h1 _ h2 he => Prod.ext he
            ((Finset.mem_filter.mp h1).2.symm.trans (he.trans (Finset.mem_filter.mp h2).2)))
          (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans
          (Finset.card_fin q)
      have hunion : (Slt ∪ Sgt) ∪ Seq = Finset.univ := by
        ext ij; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          Slt, Sgt, Seq]
        rcases lt_trichotomy ij.1 ij.2 with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      have hd1 : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun _ h1 h2 =>
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hd2 : Disjoint (Slt ∪ Sgt) Seq := Finset.disjoint_left.mpr fun _ h1 h2 => by
        have he := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with hl | hg
        · exact (ne_of_lt (Finset.mem_filter.mp hl).2) he
        · exact (ne_of_gt (Finset.mem_filter.mp hg).2) he
      have htot : Slt.card + Sgt.card + Seq.card = q * q := by
        rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      rw [hgt_eq, hlt_eq, heq_card] at htot
      cases q with
      | zero => simp at htot ⊢
      | succ q =>
        have hsq : (q + 1) * (q + 1) = (q + 1) * q + (q + 1) := by ring
        rw [hsq] at htot
        rw [Nat.add_sub_cancel]
        linarith
    rw [hval, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt Real.pi_pos)]
    congr 1
    have hc : ((Finset.univ.filter fun p : BE q => p.1.1 ≠ p.1.2).card : ℝ) =
        (q : ℝ) * ((q : ℝ) - 1) / 2 := by
      have hr : 2 * ((Finset.univ.filter fun p : BE q => p.1.1 ≠ p.1.2).card : ℝ) =
          (q : ℝ) * ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_off
      cases q with
      | zero => simp at hr ⊢
      | succ q => push_cast at hr ⊢; linarith
    rw [hc]; ring
  have hdiag_nn : 0 ≤ ∏ i : Fin q, eulerGamma (α - (i.val : ℝ) / 2) :=
    Finset.prod_nonneg fun i _ => by
      have hz : 0 < α - (i.val : ℝ) / 2 := by
        have : (i.val : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : i.val + 1 ≤ q)
        linarith
      rw [eulerGamma_eq_Gamma hz]; exact le_of_lt (Real.Gamma_pos_of_pos hz)
  rw [hdiag, hoff, ← ENNReal.ofReal_mul hdiag_nn, mul_comm]
  rfl

-- Scaled matrix gamma integral: ∫_{T>0} |T|^(α-(q+1)/2) exp(-tr(M T)/2) dT = 2^(q α) Γ_q(α) |M|^(-α)
private lemma matrix_gamma_scaled {q : ℕ} {α : ℝ} (hα : ((q : ℝ) - 1) / 2 < α)
    {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef) :
    ∫⁻ c in {c : SymVec q | (symmetricBlock c).PosDef},
      ENNReal.ofReal ((symmetricBlock c).det ^ (α - ((q : ℝ) + 1) / 2) *
        Real.exp (-Matrix.trace (M * symmetricBlock c) / 2)) ∂volume =
    ENNReal.ofReal ((2 : ℝ) ^ ((q : ℝ) * α) * multiGamma q α * M.det ^ (-α)) := by
  have hMh := hM.isHermitian
  let Q : Matrix (Fin q) (Fin q) ℝ := hMh.eigenvectorUnitary
  let d : Fin q → ℝ := hMh.eigenvalues
  have hd_pos : ∀ i : Fin q, 0 < d i := hM.eigenvalues_pos
  let A : Matrix (Fin q) (Fin q) ℝ :=
    Q * Matrix.diagonal (fun i => Real.sqrt (2 / d i)) * Qᵀ
  have hA_pos : A.PosDef := by
    have hQ1 : Qᵀ * Q = 1 := by
      simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hMh.eigenvectorUnitary
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
      simp only [A, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc], fun x hx => ?_⟩
    have hw : Qᵀ.mulVec x ≠ 0 := by
      intro h0; apply hx
      have hQ2 : Q * Qᵀ = 1 := by
        simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hMh.eigenvectorUnitary
      calc x = (Q * Qᵀ).mulVec x := by rw [hQ2, Matrix.one_mulVec]
        _ = Q.mulVec (Qᵀ.mulVec x) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by simp [h0]
    have heq : star x ⬝ᵥ A.mulVec x =
        ∑ i : Fin q, Real.sqrt (2 / d i) * (Qᵀ.mulVec x i) ^ 2 := by
      have : A.mulVec x = Q.mulVec ((Matrix.diagonal fun i => Real.sqrt (2 / d i)).mulVec (Qᵀ.mulVec x)) := by
        dsimp only [A]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [this, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [dotProduct, Matrix.mulVec_diagonal, sq]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    have hpos : ∃ i : Fin q, Qᵀ.mulVec x i ≠ 0 := by
      by_contra h; push_neg at h; exact hw (funext h)
    rcases hpos with ⟨i, hi⟩
    exact Finset.sum_pos' (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) (hd_pos i))) (sq_pos_of_ne_zero hi)⟩
  have hQ1 : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hMh.eigenvectorUnitary
  have hQ2 : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hMh.eigenvectorUnitary
  have hspec : M = Q * Matrix.diagonal d * Qᵀ := by
    simpa [Q, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hMh.spectral_theorem
  have hAMA : A * M * A = (2 : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ) := by
    have hd_sq : Matrix.diagonal (fun i => Real.sqrt (2 / d i)) * Matrix.diagonal d *
        Matrix.diagonal (fun i => Real.sqrt (2 / d i)) = (2 : ℝ) • 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, ite_mul, zero_mul, mul_ite, mul_zero, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      split_ifs with h
      · subst h
        have hsq : Real.sqrt (2 / d i) * Real.sqrt (2 / d i) = 2 / d i :=
          Real.mul_self_sqrt (le_of_lt (div_pos (by norm_num) (hd_pos i)))
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one]
        calc Real.sqrt (2 / d i) * d i * Real.sqrt (2 / d i)
            = (Real.sqrt (2 / d i) * Real.sqrt (2 / d i)) * d i := by ring
          _ = (2 / d i) * d i := by rw [hsq]
          _ = 2 := div_mul_cancel₀ _ (ne_of_gt (hd_pos i))
      · simp [h]
    calc A * M * A
        = Q * Matrix.diagonal (fun i => Real.sqrt (2 / d i)) * (Qᵀ * Q) * Matrix.diagonal d *
            (Qᵀ * Q) * Matrix.diagonal (fun i => Real.sqrt (2 / d i)) * Qᵀ := by
            simp only [A, hspec, Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i => Real.sqrt (2 / d i)) * Matrix.diagonal d *
            Matrix.diagonal (fun i => Real.sqrt (2 / d i))) * Qᵀ := by
            rw [hQ2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (2 : ℝ) • (Q * Qᵀ) := by rw [hd_sq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = (2 : ℝ) • 1 := by rw [hQ1]
  have hdetA : A.det = (2 : ℝ) ^ ((q : ℝ) / 2) * M.det ^ (-(1 / 2 : ℝ)) := by
    have hdetM : M.det = ∏ i : Fin q, d i := by
      rw [hspec, Matrix.det_mul, Matrix.det_mul, mul_comm _ (Qᵀ).det, ← mul_assoc,
        ← Matrix.det_mul, hQ2, Matrix.det_one, one_mul, Matrix.det_diagonal]
    have hdetA' : A.det = ∏ i : Fin q, Real.sqrt (2 / d i) := by
      rw [show A = Q * Matrix.diagonal (fun i => Real.sqrt (2 / d i)) * Qᵀ from rfl,
        Matrix.det_mul, Matrix.det_mul, mul_comm _ (Qᵀ).det, ← mul_assoc,
        ← Matrix.det_mul, hQ2, Matrix.det_one, one_mul, Matrix.det_diagonal]
    rw [hdetA', hdetM, ← Real.finset_prod_rpow _ _ (fun i _ => le_of_lt (hd_pos i))]
    have h2 : (2 : ℝ) ^ ((q : ℝ) / 2) = ∏ _i : Fin q, (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.sqrt_eq_rpow, Real.div_rpow (by norm_num) (le_of_lt (hd_pos i)), div_eq_mul_inv,
      ← Real.rpow_neg (le_of_lt (hd_pos i))]
  have himg : (congMap A) '' {c : SymVec q | (symmetricBlock c).PosDef} =
      {c : SymVec q | (symmetricBlock c).PosDef} := by
    have hAt : Aᵀ = A := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA_pos.isHermitian.eq
    have hinv_A : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hA_pos.det_pos)
    ext c; constructor
    · rintro ⟨u, hu, rfl⟩
      have heq : symmetricBlock (congMap A u) = Aᵀ * symmetricBlock u * A := by
        have hsym : (Aᵀ * symmetricBlock u * A).IsSymm := by
          rw [Matrix.IsSymm, Matrix.transpose_mul (Aᵀ * symmetricBlock u) A,
            Matrix.transpose_mul Aᵀ (symmetricBlock u), Matrix.transpose_transpose,
            (symmetricBlock_isSymm u).eq, Matrix.mul_assoc]
        exact symmetricBlock_eq_of_isSymm hsym
      change (symmetricBlock (congMap A u)).PosDef
      rw [heq]
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul (Aᵀ * symmetricBlock u) A,
          Matrix.transpose_mul Aᵀ (symmetricBlock u), Matrix.transpose_transpose,
          (symmetricBlock_isSymm u).eq]; simp only [Matrix.mul_assoc], fun z hz => ?_⟩
      have hw : A.mulVec z ≠ 0 := by
        intro h0; apply hz
        calc z = (A⁻¹ * A).mulVec z := by rw [Matrix.nonsing_inv_mul _ hinv_A, Matrix.one_mulVec]
          _ = A⁻¹.mulVec (A.mulVec z) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by simp [h0]
      have hq : star z ⬝ᵥ (Aᵀ * symmetricBlock u * A).mulVec z =
          star (A.mulVec z) ⬝ᵥ (symmetricBlock u).mulVec (A.mulVec z) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        congr 1; funext i; simp [star_trivial, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hu).2 hw
    · intro hc
      refine ⟨congMap A⁻¹ c, ?_, ?_⟩
      · have heq : symmetricBlock (congMap A⁻¹ c) = (A⁻¹)ᵀ * symmetricBlock c * A⁻¹ := by
          have hsym : ((A⁻¹)ᵀ * symmetricBlock c * A⁻¹).IsSymm := by
            rw [Matrix.IsSymm, Matrix.transpose_mul ((A⁻¹)ᵀ * symmetricBlock c) A⁻¹,
              Matrix.transpose_mul (A⁻¹)ᵀ (symmetricBlock c), Matrix.transpose_transpose,
              (symmetricBlock_isSymm c).eq, Matrix.mul_assoc]
          exact symmetricBlock_eq_of_isSymm hsym
        change (symmetricBlock (congMap A⁻¹ c)).PosDef
        rw [heq]
        refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.transpose_mul ((A⁻¹)ᵀ * symmetricBlock c) A⁻¹,
            Matrix.transpose_mul (A⁻¹)ᵀ (symmetricBlock c), Matrix.transpose_transpose,
            (symmetricBlock_isSymm c).eq]; simp only [Matrix.mul_assoc], fun z hz => ?_⟩
        have hw : A⁻¹.mulVec z ≠ 0 := by
          intro h0; apply hz
          calc z = (A * A⁻¹).mulVec z := by rw [Matrix.mul_nonsing_inv _ hinv_A, Matrix.one_mulVec]
            _ = A.mulVec (A⁻¹.mulVec z) := by rw [Matrix.mulVec_mulVec]
            _ = 0 := by simp [h0]
        have hq : star z ⬝ᵥ ((A⁻¹)ᵀ * symmetricBlock c * A⁻¹).mulVec z =
            star (A⁻¹.mulVec z) ⬝ᵥ (symmetricBlock c).mulVec (A⁻¹.mulVec z) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          congr 1; funext i; simp [star_trivial, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
        rw [hq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hc).2 hw
      · have h1 := congrFun (congrArg DFunLike.coe (congMap_mul A⁻¹ A)) c
        rw [Matrix.nonsing_inv_mul _ hinv_A] at h1
        change congMap A (congMap A⁻¹ c) = c
        rw [← LinearMap.comp_apply, ← h1]
        funext p; simp [congMap, symmetricBlock_apply_le]
  have hinj : Set.InjOn (congMap A) {c : SymVec q | (symmetricBlock c).PosDef} := by
    have hinv_A : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hA_pos.det_pos)
    intro u₁ _ u₂ _ he
    have h1 : congMap A⁻¹ (congMap A u₁) = congMap A⁻¹ (congMap A u₂) := congrArg _ he
    have h2 : ∀ u : SymVec q, congMap A⁻¹ (congMap A u) = u := fun u => by
      have h1 := congrFun (congrArg DFunLike.coe (congMap_mul A A⁻¹)) u
      rw [Matrix.mul_nonsing_inv _ hinv_A] at h1
      rw [← LinearMap.comp_apply, ← h1]
      funext p; simp [congMap, symmetricBlock_apply_le]
    rwa [h2, h2] at h1
  have hopen : IsOpen {c : SymVec q | (symmetricBlock c).PosDef} := isOpen_posDef_sym q
  rw [← himg]
  change ∫⁻ x in (LinearMap.toContinuousLinearMap (congMap A)) '' {c : SymVec q | (symmetricBlock c).PosDef}, _ ∂volume = _
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    hopen.measurableSet
    (fun u _ => (LinearMap.toContinuousLinearMap (congMap A)).hasFDerivAt.hasFDerivWithinAt)
    hinj]
  have hfactor :
      ∫⁻ u in {c : SymVec q | (symmetricBlock c).PosDef},
        ENNReal.ofReal |(LinearMap.toContinuousLinearMap (congMap A)).det| *
          ENNReal.ofReal ((symmetricBlock (congMap A u)).det ^ (α - ((q : ℝ) + 1) / 2) *
            Real.exp (-Matrix.trace (M * symmetricBlock (congMap A u)) / 2)) ∂volume =
      ENNReal.ofReal (A.det ^ (q + 1) * (A.det ^ 2) ^ (α - ((q : ℝ) + 1) / 2)) *
        ∫⁻ u in {c : SymVec q | (symmetricBlock c).PosDef},
          ENNReal.ofReal ((symmetricBlock u).det ^ (α - ((q : ℝ) + 1) / 2) *
            Real.exp (-Matrix.trace (symmetricBlock u))) ∂volume := by
    have hmeas_rhs : AEMeasurable (fun u : SymVec q => ENNReal.ofReal ((symmetricBlock u).det ^ (α - ((q : ℝ) + 1) / 2) *
        Real.exp (-Matrix.trace (symmetricBlock u)))) (volume.restrict {c : SymVec q | (symmetricBlock c).PosDef}) := by
      have hcont_sym : Continuous (symmetricBlock (q := q)) := continuous_matrix fun i j => by
        simp only [symmetricBlock, Matrix.of_apply]; split_ifs <;> exact continuous_apply _
      have hcont_det : Continuous fun u : SymVec q => (symmetricBlock u).det :=
        continuous_id.matrix_det.comp hcont_sym
      have hcont_on : ContinuousOn (fun u : SymVec q => ENNReal.ofReal ((symmetricBlock u).det ^ (α - ((q : ℝ) + 1) / 2) *
          Real.exp (-Matrix.trace (symmetricBlock u)))) {c | (symmetricBlock c).PosDef} := by
        refine ENNReal.continuous_ofReal.comp_continuousOn ?_
        refine (hcont_det.continuousOn.rpow_const fun u hu => Or.inl (ne_of_gt hu.det_pos)).mul ?_
        refine Real.continuous_exp.comp_continuousOn (Continuous.continuousOn ?_)
        refine (continuous_neg.comp (continuous_finsetSum _ fun i _ => ?_))
        exact (continuous_apply i).comp ((continuous_apply i).comp hcont_sym)
      exact hcont_on.aemeasurable hopen.measurableSet
    rw [← lintegral_const_mul'' _ hmeas_rhs]
    refine setLIntegral_congr_fun hopen.measurableSet fun u hu => ?_
    have hAt : Aᵀ = A := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA_pos.isHermitian.eq
    have hAu : symmetricBlock (congMap A u) = A * symmetricBlock u * A := by
      have hsym : (Aᵀ * symmetricBlock u * A).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul (Aᵀ * symmetricBlock u) A,
          Matrix.transpose_mul Aᵀ (symmetricBlock u), Matrix.transpose_transpose,
          (symmetricBlock_isSymm u).eq, Matrix.mul_assoc]
      calc symmetricBlock (congMap A u) = Aᵀ * symmetricBlock u * A := symmetricBlock_eq_of_isSymm hsym
        _ = A * symmetricBlock u * A := by rw [hAt]
    have hdet_u : (symmetricBlock (congMap A u)).det = A.det ^ 2 * (symmetricBlock u).det := by
      rw [hAu, Matrix.det_mul, Matrix.det_mul]; ring
    have htr_u : Matrix.trace (M * symmetricBlock (congMap A u)) / 2 = Matrix.trace (symmetricBlock u) := by
      have hc1 : ∀ X Y Z : Matrix (Fin q) (Fin q) ℝ,
          Matrix.trace (X * (Y * Z * Y)) = Matrix.trace ((Y * X * Y) * Z) := fun X Y Z => by
        rw [show X * (Y * Z * Y) = (X * Y * Z) * Y by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm, show Y * (X * Y * Z) = (Y * X * Y) * Z by simp only [Matrix.mul_assoc]]
      rw [hAu, hc1 M A (symmetricBlock u), hAMA, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
        smul_eq_mul]
      ring
    change ENNReal.ofReal |LinearMap.det (congMap A)| * _ = _
    rw [abs_det_congMap_posDef hA_pos, hdet_u,
      show -Matrix.trace (M * symmetricBlock (congMap A u)) / 2 =
        -(Matrix.trace (M * symmetricBlock (congMap A u)) / 2) by ring, htr_u,
      Real.mul_rpow (sq_nonneg _) (le_of_lt hu.det_pos),
      ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hA_pos.det_pos) _),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (le_of_lt hA_pos.det_pos) _) (by positivity))]
    congr 1; ring
  change (∫⁻ u in {c : SymVec q | (symmetricBlock c).PosDef},
        ENNReal.ofReal |(LinearMap.toContinuousLinearMap (congMap A)).det| *
          ENNReal.ofReal ((symmetricBlock (congMap A u)).det ^ (α - ((q : ℝ) + 1) / 2) *
            Real.exp (-Matrix.trace (M * symmetricBlock (congMap A u)) / 2)) ∂volume) = _
  rw [hfactor, matrix_gamma_integral q hα, ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (le_of_lt hA_pos.det_pos) _) (by positivity))]
  congr 1
  have hpow : A.det ^ (q + 1) * (A.det ^ 2) ^ (α - ((q : ℝ) + 1) / 2) = A.det ^ (2 * α) := by
    rw [← Real.rpow_natCast A.det (q + 1), ← Real.rpow_natCast A.det 2,
      ← Real.rpow_mul (le_of_lt hA_pos.det_pos), ← Real.rpow_add hA_pos.det_pos]
    congr 1; push_cast; ring
  rw [hpow, hdetA, Real.mul_rpow (by positivity) (by have := hM.det_pos; positivity),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (le_of_lt hM.det_pos)]
  rw [show (q : ℝ) / 2 * (2 * α) = (q : ℝ) * α by ring,
    show -(1 / 2 : ℝ) * (2 * α) = -α by ring]
  ring

-- Inversion change-of-variables S ↦ S⁻¹ on {S.PosDef}
private noncomputable def invBlock {q : ℕ} (c : SymVec q) : SymVec q :=
  fun p => (symmetricBlock c)⁻¹ p.1.1 p.1.2

private lemma invBlock_symm_eq {q : ℕ} {c : SymVec q} (hc : (symmetricBlock c).PosDef) :
    symmetricBlock (invBlock c) = (symmetricBlock c)⁻¹ := by
  refine symmetricBlock_eq_of_isSymm ?_
  have hS := symmetricBlock_isSymm c
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS.eq]

private lemma invBlock_posDef {q : ℕ} {c : SymVec q} (hc : (symmetricBlock c).PosDef) :
    (symmetricBlock (invBlock c)).PosDef := by
  rw [invBlock_symm_eq hc]
  exact hc.inv

private lemma invBlock_invol {q : ℕ} {c : SymVec q} (hc : (symmetricBlock c).PosDef) :
    invBlock (invBlock c) = c := by
  funext p
  simp only [invBlock, invBlock_symm_eq hc]
  rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt hc.det_pos))]
  exact symmetricBlock_apply_le c p

private lemma invBlock_hasFDerivAt {q : ℕ} {c : SymVec q} (hc : (symmetricBlock c).PosDef) :
    HasFDerivAt (invBlock (q := q))
      (-(LinearMap.toContinuousLinearMap (congMap (symmetricBlock c)⁻¹))) c := by
  let S := symmetricBlock c
  have hSunit : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hc.det_pos))
  let u : (Matrix (Fin q) (Fin q) ℝ)ˣ := hSunit.unit
  let toMat : SymVec q →L[ℝ] Matrix (Fin q) (Fin q) ℝ :=
    LinearMap.toContinuousLinearMap (symBlockLM q)
  let toVec : Matrix (Fin q) (Fin q) ℝ →L[ℝ] SymVec q :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M p => M p.1.1 p.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hinv_eq : ∀ d : SymVec q, (symmetricBlock d)⁻¹ = Ring.inverse (symmetricBlock d) := by
    intro d
    by_cases hd : IsUnit (symmetricBlock d)
    · rw [Ring.inverse_of_isUnit hd]
      have hdet : IsUnit (symmetricBlock d).det := (Matrix.isUnit_iff_isUnit_det _).mp hd
      exact Matrix.inv_eq_right_inv (Matrix.mul_nonsing_inv _ hdet) |> fun h => by
        have := hd.unit.mul_inv
        exact Matrix.inv_eq_right_inv (by rw [← Matrix.nonsing_inv_mul _ hdet]) |>.symm |> fun _ =>
          ((Matrix.mul_nonsing_inv _ hdet) |> fun hm =>
            calc (symmetricBlock d)⁻¹ = (symmetricBlock d)⁻¹ * (symmetricBlock d * (hd.unit⁻¹ : _)) := by
                  rw [hd.mul_val_inv, Matrix.mul_one]
              _ = ((symmetricBlock d)⁻¹ * symmetricBlock d) * (hd.unit⁻¹ : _) := by rw [Matrix.mul_assoc]
              _ = (hd.unit⁻¹ : _) := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul])
    · rw [Ring.inverse_non_unit _ hd]
      have hdet : (symmetricBlock d).det = 0 := by
        by_contra hne; exact hd ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
      simp [Matrix.inv_def, hdet]
  letI : NormedRing (Matrix (Fin q) (Fin q) ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin q) (Fin q) ℝ) := Matrix.linftyOpNormedAlgebra
  haveI : CompleteSpace (Matrix (Fin q) (Fin q) ℝ) := FiniteDimensional.complete ℝ _
  have hf1 : HasFDerivAt (fun M : Matrix (Fin q) (Fin q) ℝ => Ring.inverse M)
      (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin q) (Fin q) ℝ) (u⁻¹ : _) (u⁻¹ : _))) S :=
    hasFDerivAt_ringInverse u
  have hf2 := (toVec.hasFDerivAt.comp c (hf1.comp c toMat.hasFDerivAt))
  have hfun : (⇑toVec ∘ (fun M => Ring.inverse M) ∘ ⇑toMat) = invBlock :=
    funext fun x => funext fun p => by
      change (Ring.inverse (symmetricBlock x)) p.1.1 p.1.2 = (symmetricBlock x)⁻¹ p.1.1 p.1.2
      rw [hinv_eq x]
  rw [hfun] at hf2
  refine hf2.congr_fderiv ?_
  ext h p
  have hT : S⁻¹ᵀ = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (symmetricBlock_isSymm c).eq]
  have huinv : ((u⁻¹ : (Matrix (Fin q) (Fin q) ℝ)ˣ) : Matrix (Fin q) (Fin q) ℝ) = S⁻¹ := by
    have hmul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr (ne_of_gt hc.det_pos))
    have hmul2 : S * ((u⁻¹ : (Matrix (Fin q) (Fin q) ℝ)ˣ) : Matrix (Fin q) (Fin q) ℝ) = 1 := by
      have hspec : (u : Matrix (Fin q) (Fin q) ℝ) = S := hSunit.unit_spec
      simpa [hspec] using u.mul_inv
    calc ((u⁻¹ : (Matrix (Fin q) (Fin q) ℝ)ˣ) : Matrix (Fin q) (Fin q) ℝ)
        = (S⁻¹ * S) * _ := by rw [hmul, Matrix.one_mul]
      _ = S⁻¹ * (S * _) := by rw [Matrix.mul_assoc]
      _ = S⁻¹ := by rw [hmul2, Matrix.mul_one]
  change toVec (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin q) (Fin q) ℝ) (u⁻¹ : _) (u⁻¹ : _) (toMat h))) p =
    -((symmetricBlock c)⁻¹ᵀ * symmetricBlock h * (symmetricBlock c)⁻¹) p.1.1 p.1.2
  rw [ContinuousLinearMap.mulLeftRight_apply, map_neg, huinv]
  change -((S⁻¹ * symmetricBlock h * S⁻¹) p.1.1 p.1.2) = -((S⁻¹ᵀ * symmetricBlock h * S⁻¹) p.1.1 p.1.2)
  rw [hT]

-- Combine translation + inversion + scaled gamma integral
private lemma wishart_marginal_converge {q : ℕ} {n a : ℝ} (b : Fin q → ℝ)
    (W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ)
    (hn : (2 * q : ℝ) < n) (ha : 0 < a) (hW : W.PosDef) :
    (∫⁻ c : SymVec q,
      if (scaleMatrix a b c).PosDef then ENNReal.ofReal (wishartDensity n W (scaleMatrix a b c))
      else 0 ∂blockLebesgue q) =
    ENNReal.ofReal (densityFactor n W *
      a ^ (-n / 2) * Real.exp (-W (Sum.inl ()) (Sum.inl ()) / (2 * a)) *
      (2 : ℝ) ^ ((q : ℝ) * (n - q - 1) / 2) *
      multiGamma q ((n - q - 1) / 2) *
      (reducedMatrix a b W).det ^ (-(n - q - 1) / 2)) := by
  rw [blockLebesgue_eq_volume]
  set shift : SymVec q := fun p => b p.1.1 * b p.1.2 / a
  set M := reducedMatrix a b W
  have hM : M.PosDef := reducedMatrix_posDef a b W ha hW
  set α : ℝ := (n - q - 1) / 2
  have hα : ((q : ℝ) - 1) / 2 < α := by simp only [α]; linarith
  have htrans :
      (∫⁻ c : SymVec q,
        if (scaleMatrix a b c).PosDef then ENNReal.ofReal (wishartDensity n W (scaleMatrix a b c))
        else 0 ∂volume) =
      ∫⁻ s in {s : SymVec q | (symmetricBlock s).PosDef},
        ENNReal.ofReal (densityFactor n W * a ^ (-n / 2) *
          Real.exp (-W (Sum.inl ()) (Sum.inl ()) / (2 * a))) *
        ENNReal.ofReal ((symmetricBlock s).det ^ (-n / 2) *
          Real.exp (-Matrix.trace ((symmetricBlock s)⁻¹ * M) / 2)) ∂volume := by
    rw [← lintegral_add_right_eq_self _ shift, ← lintegral_indicator
      (isOpen_posDef_sym q).measurableSet]
    refine lintegral_congr fun s => ?_
    simp only [scaleMatrix_posDef_iff a ha b (s + shift), show s + shift - (fun p => b p.1.1 * b p.1.2 / a) = s by
      exact add_sub_cancel_right s shift]
    by_cases hs : (symmetricBlock s).PosDef
    · simp only [if_pos hs, Set.indicator_of_mem (show s ∈ {s | (symmetricBlock s).PosDef} from hs)]
      unfold wishartDensity
      rw [scaleMatrix_det a ha.ne' b (s + shift), add_sub_cancel_right,
        trace_scaleMatrix_inv_mul a ha.ne' b (s + shift) W (show W.IsSymm from by rw [Matrix.IsSymm]; simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hW.isHermitian.eq) (by simpa [shift] using hs),
        add_sub_cancel_right]
      have hdet_pow : (a * (symmetricBlock s).det) ^ (n / 2) =
          a ^ (n / 2) * (symmetricBlock s).det ^ (n / 2) :=
        Real.mul_rpow (le_of_lt ha) (le_of_lt hs.det_pos)
      have hdf_nn : 0 ≤ densityFactor n W := by
        unfold densityFactor multiGamma
        refine div_nonneg (Real.rpow_nonneg (le_of_lt hW.det_pos) _) (mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_)))
        have hz : 0 < n / 2 - (i.val : ℝ) / 2 := by
          have : (i.val : ℝ) ≤ q := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
          linarith
        rw [eulerGamma_eq_Gamma hz]; exact le_of_lt (Real.Gamma_pos_of_pos hz)
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hdf_nn (by positivity)) (le_of_lt (Real.exp_pos _)))]
      congr 1
      rw [hdet_pow, show -n / 2 = -(n / 2) by ring, Real.rpow_neg (le_of_lt ha), Real.rpow_neg (le_of_lt hs.det_pos),
        show -(W (Sum.inl ()) (Sum.inl ()) / a + Matrix.trace ((symmetricBlock s)⁻¹ * M)) / 2 =
          -W (Sum.inl ()) (Sum.inl ()) / (2 * a) + -Matrix.trace ((symmetricBlock s)⁻¹ * M) / 2 by ring,
        Real.exp_add]
      ring
    · simp only [if_neg hs, Set.indicator_of_notMem (show s ∉ {s | (symmetricBlock s).PosDef} from hs), mul_zero]
  have hopen : IsOpen {s : SymVec q | (symmetricBlock s).PosDef} := isOpen_posDef_sym q
  have hpref_nn : 0 ≤ densityFactor n W * a ^ (-n / 2) *
      Real.exp (-W (Sum.inl ()) (Sum.inl ()) / (2 * a)) := by
    unfold densityFactor multiGamma
    refine mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (le_of_lt hW.det_pos) _)
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_))))
      (by positivity)) (le_of_lt (Real.exp_pos _))
    have hz : 0 < n / 2 - (i.val : ℝ) / 2 := by
      have : (i.val : ℝ) ≤ q := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
      linarith
    rw [eulerGamma_eq_Gamma hz]; exact le_of_lt (Real.Gamma_pos_of_pos hz)
  have hmeas_int : AEMeasurable (fun s : SymVec q =>
      ENNReal.ofReal ((symmetricBlock s).det ^ (-n / 2) *
        Real.exp (-Matrix.trace ((symmetricBlock s)⁻¹ * M) / 2)))
      (volume.restrict {s : SymVec q | (symmetricBlock s).PosDef}) := by
    have hcont_sym : Continuous (symmetricBlock (q := q)) := continuous_matrix fun i j => by
      simp only [symmetricBlock, Matrix.of_apply]; split_ifs <;> exact continuous_apply _
    have hcont_det : Continuous fun s : SymVec q => (symmetricBlock s).det :=
      continuous_id.matrix_det.comp hcont_sym
    have hcont_inv : ContinuousOn (fun s : SymVec q => (symmetricBlock s)⁻¹) {s | (symmetricBlock s).PosDef} := by
      intro s hs
      have hc : ContinuousAt (fun x : SymVec q => symmetricBlock (invBlock x)) s :=
        hcont_sym.continuousAt.comp (invBlock_hasFDerivAt hs).continuousAt
      refine (hc.congr ?_).continuousWithinAt
      filter_upwards [hopen.mem_nhds hs] with x hx using invBlock_symm_eq hx
    have hcont_on : ContinuousOn (fun s : SymVec q => ENNReal.ofReal ((symmetricBlock s).det ^ (-n / 2) *
        Real.exp (-Matrix.trace ((symmetricBlock s)⁻¹ * M) / 2))) {s | (symmetricBlock s).PosDef} := by
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine (hcont_det.continuousOn.rpow_const fun s hs => Or.inl (ne_of_gt hs.det_pos)).mul ?_
      refine Real.continuous_exp.comp_continuousOn ((ContinuousOn.neg ?_).div_const 2)
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
        (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hcont_inv).mul continuousOn_const
    exact hcont_on.aemeasurable hopen.measurableSet
  rw [htrans, lintegral_const_mul'' _ hmeas_int]
  have hinv_img : (invBlock (q := q)) '' {c : SymVec q | (symmetricBlock c).PosDef} =
      {c : SymVec q | (symmetricBlock c).PosDef} := by
    ext c; constructor
    · rintro ⟨d, hd, rfl⟩; exact invBlock_posDef hd
    · intro hc; exact ⟨invBlock c, invBlock_posDef hc, invBlock_invol hc⟩
  have hinv_inj : Set.InjOn (invBlock (q := q)) {c : SymVec q | (symmetricBlock c).PosDef} :=
    fun c₁ hc₁ c₂ hc₂ he => by
      have := congrArg invBlock he
      rwa [invBlock_invol hc₁, invBlock_invol hc₂] at this
  have hinv_int :
      ∫⁻ s in {s : SymVec q | (symmetricBlock s).PosDef},
        ENNReal.ofReal ((symmetricBlock s).det ^ (-n / 2) *
          Real.exp (-Matrix.trace ((symmetricBlock s)⁻¹ * M) / 2)) ∂volume =
      ∫⁻ t in {t : SymVec q | (symmetricBlock t).PosDef},
        ENNReal.ofReal ((symmetricBlock t).det ^ (α - ((q : ℝ) + 1) / 2) *
          Real.exp (-Matrix.trace (M * symmetricBlock t) / 2)) ∂volume := by
    nth_rw 1 [← hinv_img]
    rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      hopen.measurableSet
      (fun t ht => (invBlock_hasFDerivAt ht).hasFDerivWithinAt)
      hinv_inj]
    refine (setLIntegral_congr_fun (μ := volume) hopen.measurableSet fun t ht => ?_).symm
    have hdet_inv : (symmetricBlock (invBlock t)).det = (symmetricBlock t).det⁻¹ := by
      rw [invBlock_symm_eq ht, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have htr_inv : Matrix.trace ((symmetricBlock (invBlock t))⁻¹ * M) =
        Matrix.trace (M * symmetricBlock t) := by
      rw [invBlock_symm_eq ht, Matrix.nonsing_inv_nonsing_inv _
        (isUnit_iff_ne_zero.mpr (ne_of_gt ht.det_pos)), Matrix.trace_mul_comm]
    have hjac : |(-(LinearMap.toContinuousLinearMap (congMap (symmetricBlock t)⁻¹))).det| =
        (symmetricBlock t).det ^ (-(q + 1 : ℤ)) := by
      change |(-congMap (symmetricBlock t)⁻¹).det| = _
      have hneg : (-congMap (symmetricBlock t)⁻¹) = (-1 : ℝ) • congMap (symmetricBlock t)⁻¹ := by
        ext h p; simp
      rw [hneg, LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_det_congMap_posDef ht.inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_pow,
        ← zpow_natCast, ← _root_.zpow_neg]
      congr 1
    rw [hjac, hdet_inv, htr_inv, ← ENNReal.ofReal_mul (zpow_nonneg (le_of_lt ht.det_pos) _)]
    congr 1
    rw [← mul_assoc]
    congr 1
    rw [← Real.rpow_intCast (symmetricBlock t).det (-(q + 1 : ℤ)),
      Real.inv_rpow (le_of_lt ht.det_pos), ← Real.rpow_neg (le_of_lt ht.det_pos),
      ← Real.rpow_add ht.det_pos]
    congr 1; simp only [α]; push_cast; ring
  rw [hinv_int, matrix_gamma_scaled hα hM, ← ENNReal.ofReal_mul hpref_nn]
  congr 1
  simp only [α]
  ring

-- isOpen_posDef_sym proved above via compactness of unit sphere

-- Divergence of wishartDensity for 1 ≤ q, q < n ≤ 2 * q
private lemma wishart_marginal_diverge {q : ℕ} {n a : ℝ} (b : Fin q → ℝ)
    (W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ)
    (hq : 1 ≤ q) (hqltn : (q : ℝ) < n) (hnle : n ≤ (2 * q : ℝ))
    (ha : 0 < a) (hW : W.PosDef) :
    (∫⁻ c : SymVec q,
      if (scaleMatrix a b c).PosDef then ENNReal.ofReal (wishartDensity n W (scaleMatrix a b c))
      else 0 ∂blockLebesgue q) = ∞ := by
  rw [blockLebesgue_eq_volume]
  set shift : SymVec q := fun p => b p.1.1 * b p.1.2 / a
  set M := reducedMatrix a b W
  have hM : M.PosDef := reducedMatrix_posDef a b W ha hW
  set α : ℝ := (n - q - 1) / 2
  have hdf_pos : 0 < densityFactor n W := by
    unfold densityFactor multiGamma
    refine div_pos (Real.rpow_pos_of_pos hW.det_pos _) (mul_pos (by positivity)
      (mul_pos (by positivity) (Finset.prod_pos fun i _ => ?_)))
    have hz : 0 < n / 2 - (i.val : ℝ) / 2 := by
      have : (i.val : ℝ) ≤ q := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
      linarith
    rw [eulerGamma_eq_Gamma hz]; exact Real.Gamma_pos_of_pos hz
  have hpref_pos : 0 < densityFactor n W * a ^ (-n / 2) *
      Real.exp (-W (Sum.inl ()) (Sum.inl ()) / (2 * a)) := by positivity
  -- Use Cholesky on T = S⁻¹ directly, bounding tr(M * T) ≤ Λ * tr(T) where Λ = ∑ i, |M i i| + 1 (actually ∑ᵢ eigenvalues M)!
  have htr_ub : ∀ T : Matrix (Fin q) (Fin q) ℝ, T.PosDef →
      Matrix.trace (M * T) ≤ (∑ i : Fin q, hM.isHermitian.eigenvalues i) * Matrix.trace T := by
    intro T hT
    let Q : Matrix (Fin q) (Fin q) ℝ := hM.isHermitian.eigenvectorUnitary
    have hQ1 : Q * Qᵀ = 1 := by
      simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
    have hQ2 : Qᵀ * Q = 1 := by
      simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
    have hspec : M = Q * Matrix.diagonal hM.isHermitian.eigenvalues * Qᵀ := by
      simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.spectral_theorem
    have htr_eq : Matrix.trace (M * T) =
        ∑ i : Fin q, hM.isHermitian.eigenvalues i * (Qᵀ * T * Q) i i := by
      have hcyc : Matrix.trace (Q * Matrix.diagonal hM.isHermitian.eigenvalues * Qᵀ * T) =
          Matrix.trace (Matrix.diagonal hM.isHermitian.eigenvalues * (Qᵀ * T * Q)) := by
        rw [show Q * Matrix.diagonal hM.isHermitian.eigenvalues * Qᵀ * T =
            Q * (Matrix.diagonal hM.isHermitian.eigenvalues * (Qᵀ * T)) by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      calc Matrix.trace (M * T)
          = Matrix.trace (Q * Matrix.diagonal hM.isHermitian.eigenvalues * Qᵀ * T) := by rw [← hspec]
        _ = Matrix.trace (Matrix.diagonal hM.isHermitian.eigenvalues * (Qᵀ * T * Q)) := hcyc
        _ = ∑ i : Fin q, hM.isHermitian.eigenvalues i * (Qᵀ * T * Q) i i := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    have htr_T : Matrix.trace T = ∑ i : Fin q, (Qᵀ * T * Q) i i := by
      change Matrix.trace T = Matrix.trace (Qᵀ * T * Q)
      rw [Matrix.trace_mul_cycle, hQ1, Matrix.one_mul]
    have hdiag_nn : ∀ i : Fin q, 0 ≤ (Qᵀ * T * Q) i i := fun i => by
      let e : Fin q → ℝ := Pi.single i 1
      have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hT).2 (x := Q.mulVec e)
        (fun h0 => by
          have : e = 0 := by
            calc e = (Qᵀ * Q).mulVec e := by rw [hQ2, Matrix.one_mulVec]
              _ = Qᵀ.mulVec (Q.mulVec e) := by rw [Matrix.mulVec_mulVec]
              _ = 0 := by simp [h0]
          have := congrFun this i; simp [e] at this)
      have heq : star (Q.mulVec e) ⬝ᵥ T.mulVec (Q.mulVec e) = (Qᵀ * T * Q) i i := by
        have h1 : (Qᵀ * T * Q).mulVec e = Qᵀ.mulVec (T.mulVec (Q.mulVec e)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        calc star (Q.mulVec e) ⬝ᵥ T.mulVec (Q.mulVec e)
            = (e ᵥ* Qᵀ) ⬝ᵥ T.mulVec (Q.mulVec e) := by
                congr 1; funext j; simp [star_trivial, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
          _ = e ⬝ᵥ Qᵀ.mulVec (T.mulVec (Q.mulVec e)) := (Matrix.dotProduct_mulVec e Qᵀ _).symm
          _ = e ⬝ᵥ (Qᵀ * T * Q).mulVec e := by rw [h1]
          _ = (Qᵀ * T * Q) i i := by simp [e, dotProduct, Matrix.mulVec_single, Pi.single_apply]
      exact le_of_lt (heq ▸ hp)
    rw [htr_eq, htr_T, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := hM.isHermitian.eigenvalues)
        (fun j _ => le_of_lt (hM.eigenvalues_pos j)) (Finset.mem_univ i))
      (hdiag_nn i)
  set Λ : ℝ := ∑ i : Fin q, hM.isHermitian.eigenvalues i
  have hΛ : 0 < Λ := Finset.sum_pos (fun i _ => hM.eigenvalues_pos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [← lintegral_add_right_eq_self _ shift]
  have hopen := isOpen_posDef_sym q
  -- Simplify by factoring the Cholesky integral directly with Λ/2
  have hchol_inf :
      ∫⁻ t in {t : SymVec q | (symmetricBlock t).PosDef},
        ENNReal.ofReal ((symmetricBlock t).det ^ (α - ((q : ℝ) + 1) / 2) *
          Real.exp (-(Λ / 2) * Matrix.trace (symmetricBlock t))) ∂volume = ∞ := by
    rw [← cholMap_image q, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (cholDom_isOpen q).measurableSet
      (fun R _ => (cholMap_hasFDerivAt R).hasFDerivWithinAt)
      (cholMap_injOn q)]
    have hprod_eq :
        ∫⁻ R in cholDom q,
          ENNReal.ofReal |(cholFDeriv R).det| *
            ENNReal.ofReal ((symmetricBlock (cholMap R)).det ^ (α - ((q : ℝ) + 1) / 2) *
              Real.exp (-(Λ / 2) * Matrix.trace (symmetricBlock (cholMap R)))) ∂volume =
        ∫⁻ R : SymVec q,
          ∏ p : BE q,
            (if p.1.1 = p.1.2 then
              Set.indicator (Set.Ioi (0 : ℝ))
                (fun r => ENNReal.ofReal (2 * (Λ / 2) ^ (-(α - (p.1.1.val : ℝ) / 2)) *
                  ((Real.sqrt (Λ / 2) * r) ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) *
                    Real.exp (-(Real.sqrt (Λ / 2) * r) ^ 2)) * Real.sqrt (Λ / 2))) (R p)
            else
              ENNReal.ofReal (Real.exp (-(Λ / 2) * (R p) ^ 2))) ∂volume := by
      rw [← lintegral_indicator (cholDom_isOpen q).measurableSet]
      refine lintegral_congr fun R => ?_
      by_cases hR : R ∈ cholDom q
      · rw [Set.indicator_of_mem hR, cholFDeriv_abs_det hR, cholMap_symm_eq]
        have hdet_eq : ((upperMat R)ᵀ * upperMat R).det = ∏ i : Fin q, R ⟨(i, i), le_rfl⟩ ^ 2 := by
          rw [Matrix.det_mul, Matrix.det_transpose, upperMat_det, ← sq, ← Finset.prod_pow]
        have htr_eq : Matrix.trace ((upperMat R)ᵀ * upperMat R) = ∑ p : BE q, (R p) ^ 2 := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
            upperMat, Matrix.of_apply]
          rw [← Fintype.sum_prod_type']
          have hpart : ∀ ij : Fin q × Fin q,
              (if h : ij.2 ≤ ij.1 then R ⟨(ij.2, ij.1), h⟩ else 0) *
              (if h : ij.2 ≤ ij.1 then R ⟨(ij.2, ij.1), h⟩ else 0) =
              if h : ij.2 ≤ ij.1 then (R ⟨(ij.2, ij.1), h⟩) ^ 2 else 0 := fun ij => by
            split_ifs <;> ring
          simp_rw [hpart]
          rw [show ∑ ij : Fin q × Fin q, (if h : ij.2 ≤ ij.1 then (R ⟨(ij.2, ij.1), h⟩) ^ 2 else 0) =
              ∑ ij ∈ Finset.univ.filter (fun ij : Fin q × Fin q => ij.2 ≤ ij.1),
                if h : ij.2 ≤ ij.1 then (R ⟨(ij.2, ij.1), h⟩) ^ 2 else 0 by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ij _ => by
              by_cases h : ij.2 ≤ ij.1 <;> simp [h]]
          refine Finset.sum_bij (fun ij hij => ⟨(ij.2, ij.1), (Finset.mem_filter.mp hij).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ he => Prod.ext (congrArg (fun p : BE q => p.1.2) he)
              (congrArg (fun p : BE q => p.1.1) he))
            (fun p _ => ⟨(p.1.2, p.1.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
            (fun ij hij => by simp [(Finset.mem_filter.mp hij).2])
        rw [hdet_eq, htr_eq, ← Real.finset_prod_rpow _ _ (fun i _ => sq_nonneg _)]
        have hΛ2 : 0 < Λ / 2 := by positivity
        have hsr : 0 < Real.sqrt (Λ / 2) := Real.sqrt_pos.mpr hΛ2
        have hsimp_d : ∀ (i : Fin q),
            2 * (Λ / 2) ^ (-(α - (i.val : ℝ) / 2)) *
              ((Real.sqrt (Λ / 2) * R ⟨(i, i), le_rfl⟩) ^ (2 * (α - (i.val : ℝ) / 2) - 1) *
                Real.exp (-(Real.sqrt (Λ / 2) * R ⟨(i, i), le_rfl⟩) ^ 2)) * Real.sqrt (Λ / 2) =
            2 * R ⟨(i, i), le_rfl⟩ ^ (2 * (α - (i.val : ℝ) / 2) - 1) *
              Real.exp (-(Λ / 2) * R ⟨(i, i), le_rfl⟩ ^ 2) := by
          intro i
          rw [Real.mul_rpow (le_of_lt hsr) (le_of_lt (hR i)), mul_pow,
            Real.sq_sqrt (le_of_lt hΛ2)]
          have hsrp : (Λ / 2) ^ (-(α - (i.val : ℝ) / 2)) *
              Real.sqrt (Λ / 2) ^ (2 * (α - (i.val : ℝ) / 2) - 1) * Real.sqrt (Λ / 2) = 1 := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hΛ2),
              ← Real.rpow_add hΛ2, ← Real.rpow_add hΛ2]
            have : -(α - (i.val : ℝ) / 2) + 1 / 2 * (2 * (α - (i.val : ℝ) / 2) - 1) + 1 / 2 = 0 := by ring
            rw [this, Real.rpow_zero]
          calc 2 * (Λ / 2) ^ (-(α - (i.val : ℝ) / 2)) *
                (Real.sqrt (Λ / 2) ^ (2 * (α - (i.val : ℝ) / 2) - 1) *
                  R ⟨(i, i), le_rfl⟩ ^ (2 * (α - (i.val : ℝ) / 2) - 1) *
                  Real.exp (-(Λ / 2 * R ⟨(i, i), le_rfl⟩ ^ 2))) * Real.sqrt (Λ / 2)
              = 2 * ((Λ / 2) ^ (-(α - (i.val : ℝ) / 2)) *
                  Real.sqrt (Λ / 2) ^ (2 * (α - (i.val : ℝ) / 2) - 1) * Real.sqrt (Λ / 2)) *
                  R ⟨(i, i), le_rfl⟩ ^ (2 * (α - (i.val : ℝ) / 2) - 1) *
                  Real.exp (-(Λ / 2) * R ⟨(i, i), le_rfl⟩ ^ 2) := by ring
            _ = _ := by rw [hsrp, mul_one]
        have hrhs_eq :
            ∏ p : BE q, (if p.1.1 = p.1.2 then
              Set.indicator (Set.Ioi (0 : ℝ))
                (fun r => ENNReal.ofReal (2 * (Λ / 2) ^ (-(α - (p.1.1.val : ℝ) / 2)) *
                  ((Real.sqrt (Λ / 2) * r) ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) *
                    Real.exp (-(Real.sqrt (Λ / 2) * r) ^ 2)) * Real.sqrt (Λ / 2))) (R p)
            else ENNReal.ofReal (Real.exp (-(Λ / 2) * (R p) ^ 2))) =
            ENNReal.ofReal ((2 : ℝ) ^ q *
              (∏ i : Fin q, R ⟨(i, i), le_rfl⟩ ^ (2 * (α - (i.val : ℝ) / 2) - 1)) *
              Real.exp (-(Λ / 2) * ∑ p : BE q, (R p) ^ 2)) := by
          have hsplit : ∀ p : BE q,
              (if p.1.1 = p.1.2 then
                Set.indicator (Set.Ioi (0 : ℝ))
                  (fun r => ENNReal.ofReal (2 * (Λ / 2) ^ (-(α - (p.1.1.val : ℝ) / 2)) *
                    ((Real.sqrt (Λ / 2) * r) ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) *
                      Real.exp (-(Real.sqrt (Λ / 2) * r) ^ 2)) * Real.sqrt (Λ / 2))) (R p)
              else ENNReal.ofReal (Real.exp (-(Λ / 2) * (R p) ^ 2))) =
              (if p.1.1 = p.1.2 then
                ENNReal.ofReal (2 * R ⟨(p.1.1, p.1.1), le_rfl⟩ ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1))
              else 1) * ENNReal.ofReal (Real.exp (-(Λ / 2) * (R p) ^ 2)) := by
            intro p; split_ifs with hp
            · have hp_eq : p = ⟨(p.1.1, p.1.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl hp.symm)
              rw [Set.indicator_of_mem (hp_eq ▸ hR p.1.1), hp_eq, hsimp_d p.1.1,
                ← ENNReal.ofReal_mul (by have := hR p.1.1; positivity)]
            · simp
          simp_rw [hsplit, Finset.prod_mul_distrib]
          rw [show ∏ p : BE q, ENNReal.ofReal (Real.exp (-(Λ / 2) * (R p) ^ 2)) =
              ENNReal.ofReal (Real.exp (-(Λ / 2) * ∑ p : BE q, (R p) ^ 2)) by
            rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)),
              ← Real.exp_sum, Finset.mul_sum]]
          rw [← Finset.prod_filter]
          have hf_eq : ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.1 = p.1.2),
                ENNReal.ofReal (2 * R ⟨(p.1.1, p.1.1), le_rfl⟩ ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1)) =
              ∏ i : Fin q,
                ENNReal.ofReal (2 * R ⟨(i, i), le_rfl⟩ ^ (2 * (α - (i.val : ℝ) / 2) - 1)) :=
            Finset.prod_bij (fun p _ => p.1.1)
              (fun _ _ => Finset.mem_univ _)
              (fun p₁ hp₁ p₂ hp₂ he => Subtype.ext (Prod.ext he
                ((Finset.mem_filter.mp hp₁).2.symm.trans (he.trans (Finset.mem_filter.mp hp₂).2))))
              (fun i _ => ⟨⟨(i, i), le_rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              (fun _ _ => rfl)
          rw [hf_eq, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by have := hR i; positivity),
            Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
            ← ENNReal.ofReal_mul (by
              have := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) =>
                show 0 ≤ R ⟨(i, i), le_rfl⟩ ^ (2 * (α - (i.val : ℝ) / 2) - 1) by have := hR i; positivity
              positivity)]
        rw [hrhs_eq, ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
          (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hR i)) _))]
        congr 1
        rw [show (2 : ℝ) ^ q * (∏ i : Fin q, R ⟨(i, i), le_rfl⟩ ^ (q - i.val)) *
            ((∏ i : Fin q, (R ⟨(i, i), le_rfl⟩ ^ 2) ^ (α - ((q : ℝ) + 1) / 2)) *
              Real.exp (-(Λ / 2) * ∑ p : BE q, (R p) ^ 2)) =
            (2 : ℝ) ^ q *
              (∏ i : Fin q, (R ⟨(i, i), le_rfl⟩ ^ (q - i.val) *
                (R ⟨(i, i), le_rfl⟩ ^ 2) ^ (α - ((q : ℝ) + 1) / 2))) *
              Real.exp (-(Λ / 2) * ∑ p : BE q, (R p) ^ 2) by
          rw [Finset.prod_mul_distrib]; ring]
        congr 2
        refine Finset.prod_congr rfl fun i _ => ?_
        have hri : 0 < R ⟨(i, i), le_rfl⟩ := hR i
        rw [← Real.rpow_natCast (R ⟨(i, i), le_rfl⟩) (q - i.val),
          ← Real.rpow_natCast (R ⟨(i, i), le_rfl⟩) 2,
          ← Real.rpow_mul (le_of_lt hri), ← Real.rpow_add hri]
        congr 1
        have hsub : ((q - i.val : ℕ) : ℝ) = (q : ℝ) - (i.val : ℝ) := Nat.cast_sub (le_of_lt i.isLt)
        rw [hsub]; push_cast; ring
      · rw [Set.indicator_of_notMem hR]
        simp only [cholDom, Set.mem_setOf_eq, not_forall, not_lt] at hR
        rcases hR with ⟨i, hi⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨(i, i), le_rfl⟩ : BE q)) ?_
        simp only [ite_true]
        exact Set.indicator_of_notMem (not_lt_of_ge hi) _
    rw [hprod_eq, lintegral_pi_prod (fun (p : BE q) (r : ℝ) =>
      if p.1.1 = p.1.2 then
        Set.indicator (Set.Ioi (0 : ℝ))
          (fun r => ENNReal.ofReal (2 * (Λ / 2) ^ (-(α - (p.1.1.val : ℝ) / 2)) *
            ((Real.sqrt (Λ / 2) * r) ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) *
              Real.exp (-(Real.sqrt (Λ / 2) * r) ^ 2)) * Real.sqrt (Λ / 2))) r
      else
        ENNReal.ofReal (Real.exp (-(Λ / 2) * r ^ 2))) fun p => by
      by_cases h : p.1.1 = p.1.2
      · simp only [if_pos h]
        refine Measurable.indicator ?_ measurableSet_Ioi
        exact ENNReal.measurable_ofReal.comp (by fun_prop)
      · simp only [if_neg h]
        exact ENNReal.measurable_ofReal.comp (by fun_prop)]
    let hlast : BE q := ⟨(⟨q - 1, by omega⟩, ⟨q - 1, by omega⟩), le_rfl⟩
    have hfactor_inf :
        ∫⁻ r : ℝ,
          Set.indicator (Set.Ioi (0 : ℝ))
            (fun r => ENNReal.ofReal (2 * (Λ / 2) ^ (-(α - ((q - 1 : ℕ) : ℝ) / 2)) *
              ((Real.sqrt (Λ / 2) * r) ^ (2 * (α - ((q - 1 : ℕ) : ℝ) / 2) - 1) *
                Real.exp (-(Real.sqrt (Λ / 2) * r) ^ 2)) * Real.sqrt (Λ / 2))) r ∂volume = ∞ := by
      rw [lintegral_indicator measurableSet_Ioi]
      have hsr : 0 < Real.sqrt (Λ / 2) := Real.sqrt_pos.mpr (by positivity)
      have hz : α - ((q - 1 : ℕ) : ℝ) / 2 ≤ 0 := by
        have : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hq
        rw [this]; simp only [α]; linarith
      have himg : (fun r : ℝ => Real.sqrt (Λ / 2) * r) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext u; constructor
        · rintro ⟨r, hr, rfl⟩; exact mul_pos hsr hr
        · intro hu; exact ⟨u / Real.sqrt (Λ / 2), div_pos hu hsr, mul_div_cancel₀ _ hsr.ne'⟩
      have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
        (fun r _ => ((hasDerivAt_id r |>.const_mul (Real.sqrt (Λ / 2))).hasFDerivAt.hasFDerivWithinAt))
        (fun r₁ _ r₂ _ h => mul_left_cancel₀ hsr.ne' h)
        (fun u => ENNReal.ofReal (2 * u ^ (2 * (α - ((q - 1 : ℕ) : ℝ) / 2) - 1) * Real.exp (-u ^ 2)))
      have hdet1 : (ContinuousLinearMap.toSpanSingleton ℝ (Real.sqrt (Λ / 2) * 1)).det = Real.sqrt (Λ / 2) := by
        let b1 := Module.Basis.singleton Unit ℝ
        change LinearMap.det (ContinuousLinearMap.toSpanSingleton ℝ (Real.sqrt (Λ / 2) * 1)).toLinearMap = _
        rw [← LinearMap.det_toMatrix b1, Matrix.det_unique]
        simp [b1, LinearMap.toMatrix_apply, ContinuousLinearMap.toSpanSingleton_apply]
      dsimp only [id_eq] at hchg
      rw [himg, lintegral_rpow_exp_neg_sq_eq_top hz] at hchg
      have hconst : ENNReal.ofReal ((Λ / 2) ^ (-(α - ((q - 1 : ℕ) : ℝ) / 2))) *
          ∫⁻ u in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (2 * u ^ (2 * (α - ((q - 1 : ℕ) : ℝ) / 2) - 1) * Real.exp (-u ^ 2)) ∂volume = ∞ := by
        rw [lintegral_rpow_exp_neg_sq_eq_top hz,
          ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))]
      have hmeas_u : AEMeasurable (fun r : ℝ =>
          ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ (Real.sqrt (Λ / 2) * 1)).det| *
            ENNReal.ofReal (2 * (Real.sqrt (Λ / 2) * r) ^ (2 * (α - ((q - 1 : ℕ) : ℝ) / 2) - 1) *
              Real.exp (-(Real.sqrt (Λ / 2) * r) ^ 2))) (volume.restrict (Set.Ioi (0 : ℝ))) := by
        refine (ENNReal.continuous_ofReal.comp_continuousOn ?_).aemeasurable measurableSet_Ioi |>.const_mul _
        refine ((continuousOn_const.mul ((continuous_const.mul continuous_id).continuousOn.rpow_const
          fun r hr => Or.inl (ne_of_gt (mul_pos hsr hr)))).mul ?_)
        exact Real.continuous_exp.comp_continuousOn (Continuous.continuousOn (by fun_prop))
      have heq_int :
          ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (2 * (Λ / 2) ^ (-(α - ((q - 1 : ℕ) : ℝ) / 2)) *
              ((Real.sqrt (Λ / 2) * r) ^ (2 * (α - ((q - 1 : ℕ) : ℝ) / 2) - 1) *
                Real.exp (-(Real.sqrt (Λ / 2) * r) ^ 2)) * Real.sqrt (Λ / 2)) ∂volume =
          ENNReal.ofReal ((Λ / 2) ^ (-(α - ((q - 1 : ℕ) : ℝ) / 2))) *
            ∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ (Real.sqrt (Λ / 2) * 1)).det| *
                ENNReal.ofReal (2 * (Real.sqrt (Λ / 2) * r) ^ (2 * (α - ((q - 1 : ℕ) : ℝ) / 2) - 1) *
                  Real.exp (-(Real.sqrt (Λ / 2) * r) ^ 2)) ∂volume := by
        rw [← lintegral_const_mul'' _ hmeas_u]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
        rw [hdet1, abs_of_pos hsr,
          ← ENNReal.ofReal_mul (le_of_lt hsr),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Λ / 2) ^ (-(α - ((q - 1 : ℕ) : ℝ) / 2)))]
        congr 1; ring
      rw [heq_int, ← hchg, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))]
    have hprod_pos : ∀ p : BE q, p ≠ hlast →
        0 < ∫⁻ r : ℝ, (if p.1.1 = p.1.2 then
          Set.indicator (Set.Ioi (0 : ℝ))
            (fun r => ENNReal.ofReal (2 * (Λ / 2) ^ (-(α - (p.1.1.val : ℝ) / 2)) *
              ((Real.sqrt (Λ / 2) * r) ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) *
                Real.exp (-(Real.sqrt (Λ / 2) * r) ^ 2)) * Real.sqrt (Λ / 2))) r
          else ENNReal.ofReal (Real.exp (-(Λ / 2) * r ^ 2))) ∂volume := by
      intro p _
      have hsr : 0 < Real.sqrt (Λ / 2) := Real.sqrt_pos.mpr (by positivity)
      split_ifs with hp
      · rw [lintegral_indicator measurableSet_Ioi]
        have he : 2 * (α - (p.1.1.val : ℝ) / 2) - 1 ≤ 0 ∨ 0 ≤ 2 * (α - (p.1.1.val : ℝ) / 2) - 1 := le_total _ _
        let k : ℝ := 2 * (Λ / 2) ^ (-(α - (p.1.1.val : ℝ) / 2)) *
          min ((Real.sqrt (Λ / 2)) ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1))
              ((2 * Real.sqrt (Λ / 2)) ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1)) *
          Real.exp (-(2 * Real.sqrt (Λ / 2)) ^ 2) * Real.sqrt (Λ / 2)
        have hk_pos : 0 < k := by positivity
        have hlb : ENNReal.ofReal k * volume (Set.Ioo (1 : ℝ) 2) ≤
            ∫⁻ r in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (2 * (Λ / 2) ^ (-(α - (p.1.1.val : ℝ) / 2)) *
              ((Real.sqrt (Λ / 2) * r) ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) *
                Real.exp (-(Real.sqrt (Λ / 2) * r) ^ 2)) * Real.sqrt (Λ / 2)) ∂volume := by
          rw [← setLIntegral_const]
          refine setLIntegral_mono' measurableSet_Ioo fun r hr => ENNReal.ofReal_le_ofReal ?_
          have hr0 : 0 < r := by linarith [hr.1]
          have h1 : Real.sqrt (Λ / 2) ≤ Real.sqrt (Λ / 2) * r := by nlinarith [hr.1]
          have h2 : Real.sqrt (Λ / 2) * r ≤ 2 * Real.sqrt (Λ / 2) := by nlinarith [hr.2]
          have hpow : min ((Real.sqrt (Λ / 2)) ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1))
              ((2 * Real.sqrt (Λ / 2)) ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1)) ≤
              (Real.sqrt (Λ / 2) * r) ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) := by
            rcases he with hle | hge
            · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (mul_pos hsr hr0) h2 hle)
            · exact (min_le_left _ _).trans (Real.rpow_le_rpow (le_of_lt hsr) h1 hge)
          have hexp : Real.exp (-(2 * Real.sqrt (Λ / 2)) ^ 2) ≤ Real.exp (-(Real.sqrt (Λ / 2) * r) ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [h2, hsr, hr0])
          calc k = 2 * (Λ / 2) ^ (-(α - (p.1.1.val : ℝ) / 2)) *
                (min ((Real.sqrt (Λ / 2)) ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1))
                  ((2 * Real.sqrt (Λ / 2)) ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1)) *
                  Real.exp (-(2 * Real.sqrt (Λ / 2)) ^ 2)) * Real.sqrt (Λ / 2) := by simp only [k]; ring
            _ ≤ 2 * (Λ / 2) ^ (-(α - (p.1.1.val : ℝ) / 2)) *
                ((Real.sqrt (Λ / 2) * r) ^ (2 * (α - (p.1.1.val : ℝ) / 2) - 1) *
                  Real.exp (-(Real.sqrt (Λ / 2) * r) ^ 2)) * Real.sqrt (Λ / 2) := by
                have hc1 : 0 ≤ 2 * (Λ / 2) ^ (-(α - (p.1.1.val : ℝ) / 2)) := by positivity
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul hpow hexp (le_of_lt (Real.exp_pos _))
                      (Real.rpow_nonneg (le_of_lt (mul_pos hsr hr0)) _)) hc1)
                  (le_of_lt hsr)
        have hpos_l : (0 : ℝ≥0∞) < ENNReal.ofReal k * volume (Set.Ioo (1 : ℝ) 2) := by
          rw [Real.volume_Ioo]
          exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr hk_pos))
            (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num)))
        exact lt_of_lt_of_le hpos_l (hlb.trans (lintegral_mono_set fun r hr => by show 0 < r; linarith [hr.1]))
      · have hlb : ENNReal.ofReal (Real.exp (-(Λ / 2))) * volume (Set.Ioo (0 : ℝ) 1) ≤
            ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-(Λ / 2) * r ^ 2)) ∂volume := by
          rw [← setLIntegral_const]
          refine setLIntegral_mono' measurableSet_Ioo fun r hr =>
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
              have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
              nlinarith [hr2, hΛ]))
        have hpos_l : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-(Λ / 2))) * volume (Set.Ioo (0 : ℝ) 1) := by
          rw [Real.volume_Ioo]
          exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
            (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num)))
        exact lt_of_lt_of_le hpos_l (hlb.trans (setLIntegral_le_lintegral _ _))
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ hlast)]
    rw [show ∫⁻ r : ℝ, (if hlast.1.1 = hlast.1.2 then _ else _) ∂volume = ∞ by
      simpa [hlast] using hfactor_inf]
    rw [ENNReal.top_mul]
    exact Finset.prod_ne_zero_iff.mpr fun p hp => ne_of_gt (hprod_pos p (Finset.mem_erase.mp hp).1)
  have hinv_le :
      ENNReal.ofReal (densityFactor n W * a ^ (-n / 2) *
        Real.exp (-W (Sum.inl ()) (Sum.inl ()) / (2 * a))) *
      (∫⁻ t in {t : SymVec q | (symmetricBlock t).PosDef},
        ENNReal.ofReal ((symmetricBlock t).det ^ (α - ((q : ℝ) + 1) / 2) *
          Real.exp (-(Λ / 2) * Matrix.trace (symmetricBlock t))) ∂volume) ≤
      ∫⁻ s : SymVec q,
        if (scaleMatrix a b (s + shift)).PosDef then
          ENNReal.ofReal (wishartDensity n W (scaleMatrix a b (s + shift)))
        else 0 ∂volume := by
    have hinv_img : (invBlock (q := q)) '' {c : SymVec q | (symmetricBlock c).PosDef} =
        {c : SymVec q | (symmetricBlock c).PosDef} := by
      ext c; constructor
      · rintro ⟨d, hd, rfl⟩; exact invBlock_posDef hd
      · intro hc; exact ⟨invBlock c, invBlock_posDef hc, invBlock_invol hc⟩
    have hinv_inj : Set.InjOn (invBlock (q := q)) {c : SymVec q | (symmetricBlock c).PosDef} :=
      fun c₁ hc₁ c₂ hc₂ he => by
        have := congrArg invBlock he
        rwa [invBlock_invol hc₁, invBlock_invol hc₂] at this
    calc _ ≤ ENNReal.ofReal (densityFactor n W * a ^ (-n / 2) *
              Real.exp (-W (Sum.inl ()) (Sum.inl ()) / (2 * a))) *
            (∫⁻ t in {t : SymVec q | (symmetricBlock t).PosDef},
              ENNReal.ofReal ((symmetricBlock t).det ^ (α - ((q : ℝ) + 1) / 2) *
                Real.exp (-Matrix.trace (M * symmetricBlock t) / 2)) ∂volume) := by
            refine mul_le_mul_of_nonneg_left (setLIntegral_mono' hopen.measurableSet fun t ht => ?_) bot_le
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (le_of_lt ht.det_pos) _))
            exact Real.exp_le_exp.mpr (by linarith [htr_ub _ ht])
      _ = ∫⁻ s in {s : SymVec q | (symmetricBlock s).PosDef},
            ENNReal.ofReal (wishartDensity n W (scaleMatrix a b (s + shift))) ∂volume := by
            have hchg :
                ∫⁻ s in {s : SymVec q | (symmetricBlock s).PosDef},
                  ENNReal.ofReal ((symmetricBlock s).det ^ (-n / 2) *
                    Real.exp (-Matrix.trace ((symmetricBlock s)⁻¹ * M) / 2)) ∂volume =
                ∫⁻ t in {t : SymVec q | (symmetricBlock t).PosDef},
                  ENNReal.ofReal ((symmetricBlock t).det ^ (α - ((q : ℝ) + 1) / 2) *
                    Real.exp (-Matrix.trace (M * symmetricBlock t) / 2)) ∂volume := by
              nth_rw 1 [← hinv_img]
              rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
                hopen.measurableSet
                (fun t ht => (invBlock_hasFDerivAt ht).hasFDerivWithinAt)
                hinv_inj]
              refine (setLIntegral_congr_fun (μ := volume) hopen.measurableSet fun t ht => ?_).symm
              have hdet_inv : (symmetricBlock (invBlock t)).det = (symmetricBlock t).det⁻¹ := by
                rw [invBlock_symm_eq ht, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
              have htr_inv : Matrix.trace ((symmetricBlock (invBlock t))⁻¹ * M) =
                  Matrix.trace (M * symmetricBlock t) := by
                rw [invBlock_symm_eq ht, Matrix.nonsing_inv_nonsing_inv _
                  (isUnit_iff_ne_zero.mpr (ne_of_gt ht.det_pos)), Matrix.trace_mul_comm]
              have hjac : |(-(LinearMap.toContinuousLinearMap (congMap (symmetricBlock t)⁻¹))).det| =
                  (symmetricBlock t).det ^ (-(q + 1 : ℤ)) := by
                change |(-congMap (symmetricBlock t)⁻¹).det| = _
                have hneg : (-congMap (symmetricBlock t)⁻¹) = (-1 : ℝ) • congMap (symmetricBlock t)⁻¹ := by
                  ext h p; simp
                rw [hneg, LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_det_congMap_posDef ht.inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_pow,
                  ← zpow_natCast, ← _root_.zpow_neg]
                congr 1
              rw [hjac, hdet_inv, htr_inv, ← ENNReal.ofReal_mul (zpow_nonneg (le_of_lt ht.det_pos) _)]
              congr 1; rw [← mul_assoc]; congr 1
              rw [← Real.rpow_intCast (symmetricBlock t).det (-(q + 1 : ℤ)),
                Real.inv_rpow (le_of_lt ht.det_pos), ← Real.rpow_neg (le_of_lt ht.det_pos),
                ← Real.rpow_add ht.det_pos]
              congr 1; simp only [α]; push_cast; ring
            rw [← hchg, ← lintegral_const_mul'' _ (by
              have hcont_sym : Continuous (symmetricBlock (q := q)) := continuous_matrix fun i j => by
                simp only [symmetricBlock, Matrix.of_apply]; split_ifs <;> exact continuous_apply _
              have hcont_det : Continuous fun s : SymVec q => (symmetricBlock s).det :=
                continuous_id.matrix_det.comp hcont_sym
              have hcont_inv : ContinuousOn (fun s : SymVec q => (symmetricBlock s)⁻¹) {s | (symmetricBlock s).PosDef} := by
                intro s hs
                have hc : ContinuousAt (fun x : SymVec q => symmetricBlock (invBlock x)) s :=
                  hcont_sym.continuousAt.comp (invBlock_hasFDerivAt hs).continuousAt
                refine (hc.congr ?_).continuousWithinAt
                filter_upwards [hopen.mem_nhds hs] with x hx using invBlock_symm_eq hx
              refine (ENNReal.continuous_ofReal.comp_continuousOn ?_).aemeasurable hopen.measurableSet
              refine (hcont_det.continuousOn.rpow_const fun s hs => Or.inl (ne_of_gt hs.det_pos)).mul ?_
              refine Real.continuous_exp.comp_continuousOn ((ContinuousOn.neg ?_).div_const 2)
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
              exact continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
                (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hcont_inv).mul continuousOn_const)]
            refine setLIntegral_congr_fun hopen.measurableSet fun s hs => ?_
            unfold wishartDensity
            rw [scaleMatrix_det a ha.ne' b (s + shift), add_sub_cancel_right,
              trace_scaleMatrix_inv_mul a ha.ne' b (s + shift) W (show W.IsSymm from by rw [Matrix.IsSymm]; simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hW.isHermitian.eq) (by simpa [shift] using hs),
              add_sub_cancel_right, ← ENNReal.ofReal_mul (le_of_lt hpref_pos)]
            congr 1
            rw [Real.mul_rpow (le_of_lt ha) (le_of_lt hs.det_pos),
              show -n / 2 = -(n / 2) by ring,
              Real.rpow_neg (le_of_lt ha), Real.rpow_neg (le_of_lt hs.det_pos),
              show -(W (Sum.inl ()) (Sum.inl ()) / a + Matrix.trace ((symmetricBlock s)⁻¹ * M)) / 2 =
                -W (Sum.inl ()) (Sum.inl ()) / (2 * a) + -Matrix.trace ((symmetricBlock s)⁻¹ * M) / 2 by ring,
              Real.exp_add]
            ring
      _ ≤ _ := by
            rw [← lintegral_indicator hopen.measurableSet]
            refine lintegral_mono fun s => ?_
            simp only [scaleMatrix_posDef_iff a ha b (s + shift), show s + shift - (fun p => b p.1.1 * b p.1.2 / a) = s by
      exact add_sub_cancel_right s shift]
            by_cases hs : (symmetricBlock s).PosDef
            · simp only [if_pos hs, Set.indicator_of_mem (show s ∈ {s | (symmetricBlock s).PosDef} from hs), le_refl]
            · simp only [if_neg hs, Set.indicator_of_notMem (show s ∉ {s | (symmetricBlock s).PosDef} from hs), le_refl]
  rw [hchol_inf, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hpref_pos))] at hinv_le
  exact top_unique hinv_le

-- Parent typo divergence for density (with |V|^1 instead of |V|^(n/2))
private lemma typo_marginal_diverge (q : ℕ) (n a : ℝ) (b : Fin q → ℝ)
    (W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ)
    (hqltn : (q : ℝ) < n) (ha : 0 < a) (hW : W.PosDef) :
    (∫⁻ c : SymVec q,
      if (scaleMatrix a b c).PosDef then ENNReal.ofReal (density n W (scaleMatrix a b c))
      else 0 ∂blockLebesgue q) =
      if q = 0 then ENNReal.ofReal (density n W (scaleMatrix a b 0)) else ∞ := by
  by_cases hq : q = 0
  · subst hq
    simp only [ite_true]
    have huniq : Unique (SymVec 0) :=
      { default := 0
        uniq := fun c => funext fun p => p.1.1.elim0 }
    have hvol : blockLebesgue 0 Set.univ = 1 := by
      unfold blockLebesgue; exact Measure.pi_univ _ |>.trans (by simp)
    have hpos : (scaleMatrix a b (0 : SymVec 0)).PosDef := by
      rw [scaleMatrix_posDef_iff a ha b 0]
      exact Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by ext i; exact i.elim0, fun x hx => (hx (funext fun i => i.elim0)).elim⟩
    rw [lintegral_congr fun c => show _ = ENNReal.ofReal (density n W (scaleMatrix a b 0)) by
      have : c = 0 := Subsingleton.elim c 0; rw [this, if_pos hpos]]
    rw [lintegral_const, hvol, mul_one]
  · simp only [if_neg hq]
    rw [blockLebesgue_eq_volume]
    set shift : SymVec q := fun p => b p.1.1 * b p.1.2 / a
    set M := reducedMatrix a b W
    have hM : M.PosDef := reducedMatrix_posDef a b W ha hW
    have hdf_pos : 0 < densityFactor n W := by
      unfold densityFactor multiGamma
      refine div_pos (Real.rpow_pos_of_pos hW.det_pos _) (mul_pos (by positivity)
        (mul_pos (by positivity) (Finset.prod_pos fun i _ => ?_)))
      have hz : 0 < n / 2 - (i.val : ℝ) / 2 := by
        have : (i.val : ℝ) ≤ q := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
        linarith
      rw [eulerGamma_eq_Gamma hz]; exact Real.Gamma_pos_of_pos hz
    -- Restrict to R ∈ cholDom q with R_ii ∈ (1, ∞) and |R_ij| < 1?
    -- Even simpler: integrate over S = Rᵀ R where all R_ii ∈ (1, ∞) and R_ij ∈ (0, 1):
    -- Wait: on S = diag(t_0, ..., t_{q-1}) + off-diag ∈ (0, 1/(2q))!
    let box : Set (SymVec q) :=
      Set.univ.pi fun p : BE q =>
        if p.1.1 = p.1.2 then Set.Ioi (1 : ℝ) else Set.Ioo (0 : ℝ) (1 / (2 * q))
    have hbox_meas : MeasurableSet box :=
      MeasurableSet.univ_pi fun p => by split_ifs <;> measurability
    have hbox_posDef : ∀ s ∈ box, (symmetricBlock s).PosDef := by
      intro s hs
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨symmetricBlock_isHermitian s, fun x hx => ?_⟩
      have hdiag : ∀ i : Fin q, 1 < s ⟨(i, i), le_rfl⟩ := fun i => by
        simpa using hs ⟨(i, i), le_rfl⟩ (Set.mem_univ _)
      have hoff : ∀ i j : Fin q, i ≠ j → |symmetricBlock s i j| < 1 / (2 * q) := by
        intro i j hij
        simp only [symmetricBlock, Matrix.of_apply]
        by_cases h : i ≤ j
        · have hm := hs ⟨(i, j), h⟩ (Set.mem_univ _)
          simp only [if_neg hij] at hm
          rw [dif_pos h, abs_of_pos hm.1]; exact hm.2
        · have hm := hs ⟨(j, i), le_of_not_ge h⟩ (Set.mem_univ _)
          simp only [if_neg (Ne.symm hij)] at hm
          rw [dif_neg h, abs_of_pos hm.1]; exact hm.2
      have hdom : ∀ x : Fin q → ℝ,
          ∑ i : Fin q, (x i) ^ 2 / 2 ≤ star x ⬝ᵥ (symmetricBlock s).mulVec x := by
        intro x
        have hdiag_part : ∑ i : Fin q, s ⟨(i, i), le_rfl⟩ * (x i) ^ 2 ≥ ∑ i : Fin q, (x i) ^ 2 :=
          Finset.sum_le_sum fun i _ => by nlinarith [hdiag i, sq_nonneg (x i)]
        have hoff_part :
            ∑ i : Fin q, ∑ j ∈ Finset.univ.erase i, symmetricBlock s i j * x i * x j ≥
              -(∑ i : Fin q, (x i) ^ 2 / 2) := by
          have hb : ∀ i : Fin q, ∀ j ∈ Finset.univ.erase i,
              -(1 / (2 * (q : ℝ))) * ((x i) ^ 2 / 2 + (x j) ^ 2 / 2) ≤
                symmetricBlock s i j * x i * x j := by
            intro i j hj
            have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            have ha1 := le_of_lt (hoff i j hji)
            have h1 : |symmetricBlock s i j * x i * x j| ≤
                (1 / (2 * (q : ℝ))) * ((x i) ^ 2 / 2 + (x j) ^ 2 / 2) := by
              have hxy : |x i * x j| ≤ (x i) ^ 2 / 2 + (x j) ^ 2 / 2 := by
                nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j), abs_mul (x i) (x j)]
              calc |symmetricBlock s i j * x i * x j|
                  = |symmetricBlock s i j| * |x i * x j| := by rw [mul_assoc, abs_mul]
                _ ≤ (1 / (2 * (q : ℝ))) * ((x i) ^ 2 / 2 + (x j) ^ 2 / 2) :=
                    mul_le_mul ha1 hxy (abs_nonneg _) (by positivity)
            linarith [neg_abs_le (symmetricBlock s i j * x i * x j)]
          have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
            Finset.sum_le_sum fun j hj => hb i j hj
          have hsum_rhs :
              ∑ i : Fin q, ∑ j ∈ Finset.univ.erase i,
                (-(1 / (2 * (q : ℝ))) * ((x i) ^ 2 / 2 + (x j) ^ 2 / 2)) ≥
              -(∑ i : Fin q, (x i) ^ 2 / 2) := by
            have heq : ∑ i : Fin q, ∑ j ∈ Finset.univ.erase i, ((x i) ^ 2 / 2 + (x j) ^ 2 / 2) =
                2 * ((q : ℝ) - 1) * ∑ i : Fin q, (x i) ^ 2 / 2 := by
              simp_rw [Finset.sum_add_distrib]
              have h1 : ∑ i : Fin q, ∑ _j ∈ Finset.univ.erase i, (x i) ^ 2 / 2 =
                  ((q : ℝ) - 1) * ∑ i : Fin q, (x i) ^ 2 / 2 := by
                simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_fin, nsmul_eq_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                have : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (Nat.one_le_iff_ne_zero.mpr hq)
                rw [this]
              have h2 : ∑ i : Fin q, ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 / 2 =
                  ((q : ℝ) - 1) * ∑ j : Fin q, (x j) ^ 2 / 2 := by
                have hinner : ∀ i : Fin q, ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 / 2 =
                    (∑ j : Fin q, (x j) ^ 2 / 2) - (x i) ^ 2 / 2 := fun i =>
                  eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ (fun j => (x j) ^ 2 / 2) (Finset.mem_univ i))
                simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                ring
              rw [h1, h2]; ring
            simp_rw [← Finset.mul_sum]
            rw [heq]
            have hnn : 0 ≤ ∑ i : Fin q, (x i) ^ 2 / 2 := Finset.sum_nonneg fun _ _ => by positivity
            have hqpos : (0 : ℝ) < q := by positivity
            have hle1 : (q : ℝ) - 1 ≤ q := by linarith
            have : -(1 / (2 * (q : ℝ))) * (2 * ((q : ℝ) - 1)) = -(((q : ℝ) - 1) / q) := by field_simp
            rw [← mul_assoc, this]
            have : ((q : ℝ) - 1) / q ≤ 1 := (div_le_one hqpos).mpr hle1
            nlinarith
          exact le_trans hsum_rhs hs
        have hexp : star x ⬝ᵥ (symmetricBlock s).mulVec x =
            ∑ i : Fin q, s ⟨(i, i), le_rfl⟩ * (x i) ^ 2 +
            ∑ i : Fin q, ∑ j ∈ Finset.univ.erase i, symmetricBlock s i j * x i * x j := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), symmetricBlock_apply_le s ⟨(i, i), le_rfl⟩]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun j _ => by ring
        have hhalf : ∑ i : Fin q, (x i) ^ 2 = 2 * ∑ i : Fin q, (x i) ^ 2 / 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        linarith
      have hpos : 0 < ∑ i : Fin q, (x i) ^ 2 / 2 := by
        have : ∃ i : Fin q, x i ≠ 0 := by by_contra h; push Not at h; exact hx (by ext i; exact h i)
        rcases this with ⟨i, hi⟩
        exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ i, by positivity⟩
      linarith [hdom x]
    -- On box: det(S) ≤ ∏ i, ∑ j, |S i j| ≤ ∏ i, (s_ii + 1/2) ≤ ∏ i, (3/2) * s_ii
    -- and tr(S⁻¹ M) ≤ 2 * tr(M) (since S ⪰ (1/2) I ⇒ S⁻¹ ⪯ 2 I)!
    have hdet_ub : ∀ s ∈ box, (symmetricBlock s).det ≤
        (3 / 2 : ℝ) ^ q * ∏ i : Fin q, s ⟨(i, i), le_rfl⟩ := by
      intro s hs
      have hS := hbox_posDef s hs
      have htr_le : ∀ i : Fin q,
          s ⟨(i, i), le_rfl⟩ + (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) * s ⟨(i, i), le_rfl⟩ := fun i => by
        have : 1 < s ⟨(i, i), le_rfl⟩ := by simpa using hs ⟨(i, i), le_rfl⟩ (Set.mem_univ _)
        linarith
      have hhad : (symmetricBlock s).det ≤ ∏ i : Fin q, (symmetricBlock s) i i := by
        have hch := cholMap_image q
        have hmem : s ∈ cholMap '' cholDom q := hch.symm ▸ hS
        rcases hmem with ⟨R, hR, rfl⟩
        rw [cholMap_symm_eq, Matrix.det_mul, Matrix.det_transpose, upperMat_det, ← sq, ← Finset.prod_pow]
        refine Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun i _ => ?_
        have hdiag_eq : ((upperMat R)ᵀ * upperMat R) i i =
            ∑ k : Fin q, if h : k ≤ i then (R ⟨(k, i), h⟩) ^ 2 else 0 := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, upperMat, Matrix.of_apply]
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        rw [hdiag_eq]
        have := Finset.single_le_sum
          (f := fun k : Fin q => if h : k ≤ i then (R ⟨(k, i), h⟩) ^ 2 else 0)
          (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ i)
        simpa using this
      calc (symmetricBlock s).det
          ≤ ∏ i : Fin q, s ⟨(i, i), le_rfl⟩ := by
              refine hhad.trans_eq (Finset.prod_congr rfl fun i _ => symmetricBlock_apply_le s ⟨(i, i), le_rfl⟩)
        _ ≤ (3 / 2 : ℝ) ^ q * ∏ i : Fin q, s ⟨(i, i), le_rfl⟩ := by
              have hnn : 0 ≤ ∏ i : Fin q, s ⟨(i, i), le_rfl⟩ :=
                Finset.prod_nonneg fun i _ => by
                  have : 1 < s ⟨(i, i), le_rfl⟩ := by simpa using hs ⟨(i, i), le_rfl⟩ (Set.mem_univ _)
                  linarith
              have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
              nlinarith
    have htr_inv_ub : ∀ s ∈ box, Matrix.trace ((symmetricBlock s)⁻¹ * M) ≤ 2 * Matrix.trace M := by
      intro s hs
      have hS := hbox_posDef s hs
      have hS_half : ∀ x : Fin q → ℝ,
          ∑ i : Fin q, (x i) ^ 2 / 2 ≤ star x ⬝ᵥ (symmetricBlock s).mulVec x := by
        intro x
        have hdiag : ∀ i : Fin q, 1 < s ⟨(i, i), le_rfl⟩ := fun i => by
          simpa using hs ⟨(i, i), le_rfl⟩ (Set.mem_univ _)
        have hoff : ∀ i j : Fin q, i ≠ j → |symmetricBlock s i j| < 1 / (2 * q) := by
          intro i j hij
          simp only [symmetricBlock, Matrix.of_apply]
          by_cases h : i ≤ j
          · have hm := hs ⟨(i, j), h⟩ (Set.mem_univ _)
            simp only [if_neg hij] at hm
            rw [dif_pos h, abs_of_pos hm.1]; exact hm.2
          · have hm := hs ⟨(j, i), le_of_not_ge h⟩ (Set.mem_univ _)
            simp only [if_neg (Ne.symm hij)] at hm
            rw [dif_neg h, abs_of_pos hm.1]; exact hm.2
        have hdiag_part : ∑ i : Fin q, (x i) ^ 2 ≤ ∑ i : Fin q, s ⟨(i, i), le_rfl⟩ * (x i) ^ 2 :=
          Finset.sum_le_sum fun i _ => by nlinarith [hdiag i, sq_nonneg (x i)]
        have hoff_part :
            -(∑ i : Fin q, (x i) ^ 2 / 2) ≤
              ∑ i : Fin q, ∑ j ∈ Finset.univ.erase i, symmetricBlock s i j * x i * x j := by
          have hb : ∀ i : Fin q, ∀ j ∈ Finset.univ.erase i,
              -(1 / (2 * (q : ℝ))) * ((x i) ^ 2 / 2 + (x j) ^ 2 / 2) ≤
                symmetricBlock s i j * x i * x j := by
            intro i j hj
            have ha1 := le_of_lt (hoff i j (Finset.mem_erase.mp hj).1.symm)
            have h1 : |symmetricBlock s i j * x i * x j| ≤
                (1 / (2 * (q : ℝ))) * ((x i) ^ 2 / 2 + (x j) ^ 2 / 2) := by
              have hxy : |x i * x j| ≤ (x i) ^ 2 / 2 + (x j) ^ 2 / 2 := by
                nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j), abs_mul (x i) (x j)]
              calc |symmetricBlock s i j * x i * x j|
                  = |symmetricBlock s i j| * |x i * x j| := by rw [mul_assoc, abs_mul]
                _ ≤ (1 / (2 * (q : ℝ))) * ((x i) ^ 2 / 2 + (x j) ^ 2 / 2) :=
                    mul_le_mul ha1 hxy (abs_nonneg _) (by positivity)
            linarith [neg_abs_le (symmetricBlock s i j * x i * x j)]
          have hsum_rhs : -(∑ i : Fin q, (x i) ^ 2 / 2) ≤
              ∑ i : Fin q, ∑ j ∈ Finset.univ.erase i,
                (-(1 / (2 * (q : ℝ))) * ((x i) ^ 2 / 2 + (x j) ^ 2 / 2)) := by
            simp_rw [← Finset.mul_sum]
            have heq : ∑ i : Fin q, ∑ j ∈ Finset.univ.erase i, ((x i) ^ 2 / 2 + (x j) ^ 2 / 2) =
                2 * ((q : ℝ) - 1) * ∑ i : Fin q, (x i) ^ 2 / 2 := by
              simp_rw [Finset.sum_add_distrib]
              have h1 : ∑ i : Fin q, ∑ _j ∈ Finset.univ.erase i, (x i) ^ 2 / 2 =
                  ((q : ℝ) - 1) * ∑ i : Fin q, (x i) ^ 2 / 2 := by
                simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_fin, nsmul_eq_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by rw [Nat.cast_sub (by omega)]; simp
              have h2 : ∑ i : Fin q, ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 / 2 =
                  ((q : ℝ) - 1) * ∑ j : Fin q, (x j) ^ 2 / 2 := by
                have hinner : ∀ i : Fin q, ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 / 2 =
                    (∑ j : Fin q, (x j) ^ 2 / 2) - (x i) ^ 2 / 2 := fun i =>
                  eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ (fun j => (x j) ^ 2 / 2) (Finset.mem_univ i))
                simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                ring
              rw [h1, h2]; ring
            rw [heq]
            have hnn : 0 ≤ ∑ i : Fin q, (x i) ^ 2 / 2 := Finset.sum_nonneg fun _ _ => by positivity
            have hqpos : (0 : ℝ) < q := by positivity
            have : -(1 / (2 * (q : ℝ))) * (2 * ((q : ℝ) - 1)) = -(((q : ℝ) - 1) / q) := by field_simp
            rw [← mul_assoc, this]
            have : ((q : ℝ) - 1) / q ≤ 1 := (div_le_one hqpos).mpr (by linarith)
            nlinarith
          exact le_trans hsum_rhs (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hb i j hj)
        have hexp : star x ⬝ᵥ (symmetricBlock s).mulVec x =
            ∑ i : Fin q, s ⟨(i, i), le_rfl⟩ * (x i) ^ 2 +
            ∑ i : Fin q, ∑ j ∈ Finset.univ.erase i, symmetricBlock s i j * x i * x j := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), symmetricBlock_apply_le s ⟨(i, i), le_rfl⟩]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun j _ => by ring
        have hhalf : ∑ i : Fin q, (x i) ^ 2 = 2 * ∑ i : Fin q, (x i) ^ 2 / 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        linarith
      -- Every eigenvalue of S is ≥ 1/2, so every diagonal entry of S⁻¹ is ≤ 2, wait tr(S⁻¹ M) ≤ 2 tr(M)
      have heig_lb : ∀ i : Fin q, 1 / 2 ≤ hS.isHermitian.eigenvalues i := by
        intro i
        let v := hS.isHermitian.eigenvectorBasis i
        have hv : ∑ j : Fin q, (v j) ^ 2 = 1 := by
          have := hS.isHermitian.eigenvectorBasis.orthonormal.1 i
          rw [EuclideanSpace.norm_eq] at this
          have hsq : ∑ j : Fin q, ‖v j‖ ^ 2 = 1 := by
            have := congrArg (· ^ 2) this
            rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at this
          simpa [Real.norm_eq_abs, sq_abs] using hsq
        have hev : star (v : Fin q → ℝ) ⬝ᵥ (symmetricBlock s).mulVec v = hS.isHermitian.eigenvalues i := by
          have h1 := hS.isHermitian.mulVec_eigenvectorBasis i
          have : (symmetricBlock s).mulVec v = hS.isHermitian.eigenvalues i • (v : Fin q → ℝ) := by
            ext j; simpa using congrFun h1 j
          rw [this, dotProduct_smul, smul_eq_mul]
          have : star (v : Fin q → ℝ) ⬝ᵥ v = 1 := by simpa [dotProduct, sq] using hv
          rw [this, mul_one]
        have := hS_half v
        rw [← Finset.sum_div, hv, hev] at this
        exact this
      let Q : Matrix (Fin q) (Fin q) ℝ := hS.isHermitian.eigenvectorUnitary
      have hQ1 : Q * Qᵀ = 1 := by
        simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hS.isHermitian.eigenvectorUnitary
      have hQ2 : Qᵀ * Q = 1 := by
        simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_star_mul_self hS.isHermitian.eigenvectorUnitary
      have hspec_inv : (symmetricBlock s)⁻¹ =
          Q * Matrix.diagonal (fun i => (hS.isHermitian.eigenvalues i)⁻¹) * Qᵀ := by
        refine Matrix.inv_eq_right_inv ?_
        have hspec : symmetricBlock s = Q * Matrix.diagonal hS.isHermitian.eigenvalues * Qᵀ := by
          simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.spectral_theorem
        have hmul_eq : ∀ A B : Matrix (Fin q) (Fin q) ℝ,
            (Q * Matrix.diagonal hS.isHermitian.eigenvalues * Qᵀ) *
              (Q * Matrix.diagonal (fun i => (hS.isHermitian.eigenvalues i)⁻¹) * Qᵀ) =
            Q * Matrix.diagonal hS.isHermitian.eigenvalues * (Qᵀ * Q) *
              Matrix.diagonal (fun i => (hS.isHermitian.eigenvalues i)⁻¹) * Qᵀ := fun _ _ => by
          simp only [Matrix.mul_assoc]
        calc symmetricBlock s * (Q * Matrix.diagonal (fun i => (hS.isHermitian.eigenvalues i)⁻¹) * Qᵀ)
            = Q * Matrix.diagonal hS.isHermitian.eigenvalues * (Qᵀ * Q) *
                Matrix.diagonal (fun i => (hS.isHermitian.eigenvalues i)⁻¹) * Qᵀ := by
                rw [show symmetricBlock s * (Q * Matrix.diagonal (fun i => (hS.isHermitian.eigenvalues i)⁻¹) * Qᵀ) =
                  (Q * Matrix.diagonal hS.isHermitian.eigenvalues * Qᵀ) *
                  (Q * Matrix.diagonal (fun i => (hS.isHermitian.eigenvalues i)⁻¹) * Qᵀ) from
                  congrArg (· * _) hspec]
                exact hmul_eq 0 0
          _ = Q * (Matrix.diagonal hS.isHermitian.eigenvalues *
                Matrix.diagonal (fun i => (hS.isHermitian.eigenvalues i)⁻¹)) * Qᵀ := by
                rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Q * 1 * Qᵀ := by
                congr 2; ext i j
                simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
                split_ifs with h
                · subst h; exact mul_inv_cancel₀ (ne_of_gt (hS.eigenvalues_pos i))
                · rfl
          _ = 1 := by rw [Matrix.mul_one, hQ1]
      rw [hspec_inv, Matrix.mul_assoc, Matrix.trace_mul_cycle]
      have htr_M : Matrix.trace M = ∑ i : Fin q, (Qᵀ * M * Q) i i := by
        change Matrix.trace M = Matrix.trace (Qᵀ * M * Q)
        rw [Matrix.trace_mul_cycle, hQ1, Matrix.one_mul]
      have hdiag_M : ∀ i : Fin q, 0 ≤ (Qᵀ * M * Q) i i := fun i => by
        let e : Fin q → ℝ := Pi.single i 1
        have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 (x := Q.mulVec e)
          (fun h0 => by
            have : e = 0 := by
              calc e = (Qᵀ * Q).mulVec e := by rw [hQ2, Matrix.one_mulVec]
                _ = Qᵀ.mulVec (Q.mulVec e) := by rw [Matrix.mulVec_mulVec]
                _ = 0 := by simp [h0]
            have := congrFun this i; simp [e] at this)
        have heq : star (Q.mulVec e) ⬝ᵥ M.mulVec (Q.mulVec e) = (Qᵀ * M * Q) i i := by
          have h1 : (Qᵀ * M * Q).mulVec e = Qᵀ.mulVec (M.mulVec (Q.mulVec e)) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          calc star (Q.mulVec e) ⬝ᵥ M.mulVec (Q.mulVec e)
              = (e ᵥ* Qᵀ) ⬝ᵥ M.mulVec (Q.mulVec e) := by
                  congr 1; funext j; simp [star_trivial, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
            _ = e ⬝ᵥ Qᵀ.mulVec (M.mulVec (Q.mulVec e)) := (Matrix.dotProduct_mulVec e Qᵀ _).symm
            _ = e ⬝ᵥ (Qᵀ * M * Q).mulVec e := by rw [h1]
            _ = (Qᵀ * M * Q) i i := by simp [e, dotProduct, Matrix.mulVec_single, Pi.single_apply]
        exact le_of_lt (heq ▸ hp)
      rw [Matrix.trace_mul_comm (Qᵀ * M * Q),
        show Matrix.trace (Matrix.diagonal (fun i => (hS.isHermitian.eigenvalues i)⁻¹) * (Qᵀ * M * Q)) =
          ∑ i : Fin q, (hS.isHermitian.eigenvalues i)⁻¹ * (Qᵀ * M * Q) i i by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]]
      rw [htr_M, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hinv_le : (hS.isHermitian.eigenvalues i)⁻¹ ≤ 2 := by
        have hpos : 0 < hS.isHermitian.eigenvalues i := hS.eigenvalues_pos i
        rw [inv_le_comm₀ hpos (by norm_num)]; linarith [heig_lb i]
      exact mul_le_mul_of_nonneg_right hinv_le (hdiag_M i)
    set c0 : ℝ := densityFactor n W *
      Real.exp (-W (Sum.inl ()) (Sum.inl ()) / (2 * a) - Matrix.trace M) / (a * (3 / 2 : ℝ) ^ q)
    have hc0_pos : 0 < c0 := by positivity
    rw [← lintegral_add_right_eq_self _ shift]
    have hlb :
        ENNReal.ofReal c0 *
          ∫⁻ s : SymVec q,
            ∏ p : BE q,
              (if p.1.1 = p.1.2 then Set.indicator (Set.Ioi (1 : ℝ)) (fun r => ENNReal.ofReal r⁻¹) (s p)
               else Set.indicator (Set.Ioo (0 : ℝ) (1 / (2 * q))) (fun _ => 1) (s p)) ∂volume ≤
        ∫⁻ s : SymVec q,
          if (scaleMatrix a b (s + shift)).PosDef then
            ENNReal.ofReal (density n W (scaleMatrix a b (s + shift)))
          else 0 ∂volume := by
      rw [← lintegral_const_mul _ (Finset.measurable_prod _ fun p _ => by
        split_ifs
        · exact (Measurable.indicator (ENNReal.measurable_ofReal.comp measurable_inv) measurableSet_Ioi).comp (measurable_pi_apply p)
        · exact (Measurable.indicator measurable_const measurableSet_Ioo).comp (measurable_pi_apply p))]
      refine lintegral_mono fun s => ?_
      by_cases hs : s ∈ box
      · have hS := hbox_posDef s hs
        rw [scaleMatrix_posDef_iff a ha b (s + shift), add_sub_cancel_right, if_pos hS]
        have hprod_s :
            ∏ p : BE q,
              (if p.1.1 = p.1.2 then Set.indicator (Set.Ioi (1 : ℝ)) (fun r => ENNReal.ofReal r⁻¹) (s p)
               else Set.indicator (Set.Ioo (0 : ℝ) (1 / (2 * q))) (fun _ => 1) (s p)) =
            ENNReal.ofReal ((∏ i : Fin q, s ⟨(i, i), le_rfl⟩)⁻¹) := by
          have h1 : ∀ p : BE q,
              (if p.1.1 = p.1.2 then Set.indicator (Set.Ioi (1 : ℝ)) (fun r => ENNReal.ofReal r⁻¹) (s p)
               else Set.indicator (Set.Ioo (0 : ℝ) (1 / (2 * q))) (fun _ => 1) (s p)) =
              if p.1.1 = p.1.2 then ENNReal.ofReal (s ⟨(p.1.1, p.1.1), le_rfl⟩)⁻¹ else 1 := by
            intro p
            have hm := hs p (Set.mem_univ _)
            split_ifs with hp
            · have hpe : p = ⟨(p.1.1, p.1.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl hp.symm)
              simp only [if_pos hp] at hm
              rw [Set.indicator_of_mem hm, hpe]
            · simp only [if_neg hp] at hm
              rw [Set.indicator_of_mem hm]
          simp_rw [h1, ← Finset.prod_filter]
          have hbij : ∏ p ∈ Finset.univ.filter (fun p : BE q => p.1.1 = p.1.2),
                ENNReal.ofReal (s ⟨(p.1.1, p.1.1), le_rfl⟩)⁻¹ =
              ∏ i : Fin q, ENNReal.ofReal (s ⟨(i, i), le_rfl⟩)⁻¹ :=
            Finset.prod_bij (fun p _ => p.1.1)
              (fun _ _ => Finset.mem_univ _)
              (fun p₁ hp₁ p₂ hp₂ he => Subtype.ext (Prod.ext he
                ((Finset.mem_filter.mp hp₁).2.symm.trans (he.trans (Finset.mem_filter.mp hp₂).2))))
              (fun i _ => ⟨⟨(i, i), le_rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              (fun _ _ => rfl)
          rw [hbij, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by
            have : 1 < s ⟨(i, i), le_rfl⟩ := by simpa using hs ⟨(i, i), le_rfl⟩ (Set.mem_univ _)
            positivity), Finset.prod_inv_distrib]
        rw [hprod_s, ← ENNReal.ofReal_mul (le_of_lt hc0_pos)]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold density
        rw [scaleMatrix_det a ha.ne' b (s + shift), add_sub_cancel_right,
          trace_scaleMatrix_inv_mul a ha.ne' b (s + shift) W (show W.IsSymm from by rw [Matrix.IsSymm]; simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hW.isHermitian.eq) (by simpa [shift] using hS),
          add_sub_cancel_right]
        have hdp : 0 < a * (symmetricBlock s).det := mul_pos ha hS.det_pos
        have hprod_pos : 0 < ∏ i : Fin q, s ⟨(i, i), le_rfl⟩ :=
          Finset.prod_pos fun i _ => by
            have : 1 < s ⟨(i, i), le_rfl⟩ := by simpa using hs ⟨(i, i), le_rfl⟩ (Set.mem_univ _)
            linarith
        have hdet_le := hdet_ub s hs
        have htr_le := htr_inv_ub s hs
        calc c0 * (∏ i : Fin q, s ⟨(i, i), le_rfl⟩)⁻¹
            = densityFactor n W *
                Real.exp (-W (Sum.inl ()) (Sum.inl ()) / (2 * a) - Matrix.trace M) /
                (a * ((3 / 2 : ℝ) ^ q * ∏ i : Fin q, s ⟨(i, i), le_rfl⟩)) := by
                simp only [c0]; ring
          _ ≤ densityFactor n W *
                Real.exp (-(W (Sum.inl ()) (Sum.inl ()) / a + Matrix.trace ((symmetricBlock s)⁻¹ * M)) / 2) /
                (a * (symmetricBlock s).det) := by
                refine div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by ring_nf at htr_le ⊢; linarith)) (le_of_lt hdf_pos))
                  hdp (mul_le_mul_of_nonneg_left hdet_le (le_of_lt ha))
      · have hex : ∃ p : BE q, s p ∉
            (if p.1.1 = p.1.2 then Set.Ioi (1 : ℝ) else Set.Ioo (0 : ℝ) (1 / (2 * q))) := by
          by_contra hall; push_neg at hall; exact hs fun p _ => hall p
        rcases hex with ⟨p, hp⟩
        have hz : (if p.1.1 = p.1.2 then Set.indicator (Set.Ioi (1 : ℝ)) (fun r => ENNReal.ofReal r⁻¹) (s p)
            else Set.indicator (Set.Ioo (0 : ℝ) (1 / (2 * q))) (fun _ => 1) (s p)) = 0 := by
          split_ifs with he
          · simp only [if_pos he] at hp; exact Set.indicator_of_notMem hp _
          · simp only [if_neg he] at hp; exact Set.indicator_of_notMem hp _
        rw [Finset.prod_eq_zero (Finset.mem_univ p) hz, mul_zero]; exact bot_le
    have hbox_inf :
        ∫⁻ s : SymVec q,
          ∏ p : BE q,
            (if p.1.1 = p.1.2 then Set.indicator (Set.Ioi (1 : ℝ)) (fun r => ENNReal.ofReal r⁻¹) (s p)
             else Set.indicator (Set.Ioo (0 : ℝ) (1 / (2 * q))) (fun _ => 1) (s p)) ∂volume = ∞ := by
      rw [lintegral_pi_prod (fun (p : BE q) (r : ℝ) =>
        if p.1.1 = p.1.2 then Set.indicator (Set.Ioi (1 : ℝ)) (fun r => ENNReal.ofReal r⁻¹) r
        else Set.indicator (Set.Ioo (0 : ℝ) (1 / (2 * q))) (fun _ => 1) r) fun p => by
        by_cases h : p.1.1 = p.1.2
        · simp only [if_pos h]; exact Measurable.indicator (ENNReal.measurable_ofReal.comp measurable_inv) measurableSet_Ioi
        · simp only [if_neg h]; exact Measurable.indicator measurable_const measurableSet_Ioo]
      let p0 : BE q := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p0)]
      have h1d : ∫⁻ r : ℝ, Set.indicator (Set.Ioi (1 : ℝ)) (fun r => ENNReal.ofReal r⁻¹) r ∂volume = ∞ := by
        rw [lintegral_indicator measurableSet_Ioi]
        by_contra hne
        have hlt : ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal r⁻¹ ∂volume < ∞ := lt_top_iff_ne_top.mpr hne
        have hsum : ∀ n : ℕ, (n : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤
            ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal r⁻¹ ∂volume := by
          intro n
          have hsub : ⋃ k ∈ Finset.range n, Set.Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) ⊆ Set.Ioi (1 : ℝ) := by
            intro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨k, _, hxk⟩
            exact lt_of_le_of_lt (one_le_pow₀ (by norm_num)) hxk.1
          have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ)
              (fun k => Set.Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := by
            intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · have : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
              linarith [hxi.2, hxj.1]
            · have : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
              linarith [hxj.2, hxi.1]
          calc (n : ℝ≥0∞) * ENNReal.ofReal (1 / 2)
              = ∑ _k ∈ Finset.range n, ENNReal.ofReal (1 / 2) := by simp
            _ ≤ ∑ k ∈ Finset.range n,
                  ∫⁻ r in Set.Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ENNReal.ofReal r⁻¹ ∂volume := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioo fun r hr =>
                    ENNReal.ofReal_le_ofReal (inv_anti₀ (by linarith [hr.1, show (0 : ℝ) < 2 ^ k by positivity])
                      (le_of_lt hr.2)))
                  rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have : (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ k = (2 : ℝ) ^ k := by ring
                  rw [this, show ((2 : ℝ) ^ (k + 1))⁻¹ * (2 : ℝ) ^ k = 1 / 2 by
                    have : (2 : ℝ) ^ k ≠ 0 := by positivity
                    rw [pow_succ]; field_simp]
            _ = ∫⁻ r in ⋃ k ∈ Finset.range n, Set.Ioo ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
                  ENNReal.ofReal r⁻¹ ∂volume :=
                  (lintegral_biUnion_finset hdisj (fun _ _ => measurableSet_Ioo) _).symm
            _ ≤ ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal r⁻¹ ∂volume := lintegral_mono_set hsub
        have hc : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
        have hnat : Filter.Tendsto (fun n : ℕ => (n : ℝ≥0∞)) Filter.atTop (nhds ∞) := by
          rw [ENNReal.tendsto_nhds_top_iff_nnreal]
          intro x
          obtain ⟨n, hn⟩ := exists_nat_gt (x : ℝ)
          refine Filter.eventually_atTop.mpr ⟨n, fun m hm => ?_⟩
          have h1 : (x : ℝ) < (m : ℝ) := lt_of_lt_of_le hn (Nat.cast_le.mpr hm)
          exact_mod_cast h1
        have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ≥0∞) * ENNReal.ofReal (1 / 2))
            Filter.atTop (nhds ∞) := by
          simpa [ENNReal.top_mul (ne_of_gt hc)] using
            ENNReal.Tendsto.mul_const hnat (Or.inr (ENNReal.ofReal_ne_top (r := 1 / 2)))
        exact not_top_lt (lt_of_le_of_lt (le_of_tendsto ht (Filter.Eventually.of_forall hsum)) hlt)
      rw [show ∫⁻ r : ℝ, (if p0.1.1 = p0.1.2 then _ else _) ∂volume = ∞ by simpa [p0] using h1d]
      rw [ENNReal.top_mul]
      refine Finset.prod_ne_zero_iff.mpr fun p _ => ne_of_gt ?_
      split_ifs
      · rw [lintegral_indicator measurableSet_Ioi]
        refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < volume (Set.Ioo (1 : ℝ) 2) * ENNReal.ofReal (1 / 2) by
          rw [Real.volume_Ioo]; exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num)))
            (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num)))) ?_
        rw [mul_comm, ← setLIntegral_const]
        exact (setLIntegral_mono' measurableSet_Ioo fun r hr =>
          ENNReal.ofReal_le_ofReal (by
            rw [one_div]; exact inv_anti₀ (by linarith [hr.1]) (le_of_lt hr.2))).trans
          (lintegral_mono_set fun r hr => hr.1)
      · rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, one_mul, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by simp only [sub_zero]; positivity)
    rw [hbox_inf, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hc0_pos))] at hlb
    exact top_unique hlb

private lemma wishart_p2 (n a : ℝ) (b : Fin 1 → ℝ)
    (W : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ)
    (hn : (2 : ℝ) < n) (ha : 0 < a) (hW : W.PosDef) :
    (∫⁻ c : BlockEntries 1 → ℝ,
      if (scaleMatrix a b c).PosDef then
        ENNReal.ofReal (wishartDensity n W (scaleMatrix a b c))
      else 0 ∂blockLebesgue 1) =
    ENNReal.ofReal (densityFactor n W *
      a ^ (-n / 2) * Real.exp (-W (Sum.inl ()) (Sum.inl ()) / (2 * a)) *
      (2 : ℝ) ^ ((n - 2) / 2) * eulerGamma ((n - 2) / 2) *
      (W (Sum.inr 0) (Sum.inr 0) -
        2 * W (Sum.inr 0) (Sum.inl ()) * b 0 / a +
        W (Sum.inl ()) (Sum.inl ()) * b 0 ^ 2 / a ^ 2) ^ (-(n - 2) / 2)) := by
  have h := wishart_marginal_converge b W (by simpa using hn) ha hW
  rw [h]
  congr 1
  have hmg : multiGamma 1 ((n - (1 : ℕ) - 1) / 2) = eulerGamma ((n - 2) / 2) := by
    simp [multiGamma, show (n - 1 - 1) / 2 = (n - 2) / 2 by ring]
  have hdet : (reducedMatrix a b W).det =
      W (Sum.inr 0) (Sum.inr 0) -
        2 * W (Sum.inr 0) (Sum.inl ()) * b 0 / a +
        W (Sum.inl ()) (Sum.inl ()) * b 0 ^ 2 / a ^ 2 := by
    rw [Matrix.det_unique]; simp [reducedMatrix]; ring
  rw [hmg, hdet]
  push_cast
  ring_nf

end OMA_mo_398216_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_398216_c2.main :=
  ⟨OMA_mo_398216_c2_proof.typo_marginal_diverge,
   fun _ a b W ha hW => OMA_mo_398216_c2_proof.reducedMatrix_posDef a b W ha hW,
   fun _ _ _ b W hn ha hW => OMA_mo_398216_c2_proof.wishart_marginal_converge b W hn ha hW,
   fun _ _ _ b W hq hqltn hnle ha hW => OMA_mo_398216_c2_proof.wishart_marginal_diverge b W hq hqltn hnle ha hW,
   OMA_mo_398216_c2_proof.wishart_p2⟩
