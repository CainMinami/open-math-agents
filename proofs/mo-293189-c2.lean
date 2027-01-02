import OMAStatements.S_mo_293189_c2

open Matrix
namespace OMA.S_mo_293189_c2
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem update_entry (M : Sq (More ι)) (i j : ι) :
    (update M).val i j = M (rest i) (rest j) -
      M (rest i) top / M top top * M top (rest j) := rfl

private theorem step_correct (M : Sq (More ι)) (next : Sq ι → Run ℝ)
    (ih : ∀ D, (next D).val = |D.det|) (hp : M top top ≠ 0) :
    (step M next).val = |M.det| := by
  let L : Matrix ι Unit ℝ := fun i _ => -(M (rest i) top / M top top)
  have hC : L * M.toBlocks₁₁ + M.toBlocks₂₁ = 0 := by
    ext i j
    simp only [Matrix.add_apply, mul_apply, Fintype.sum_unique]
    change -(M (rest i) top / M top top) * M top top + M (rest i) top = 0
    rw [neg_mul, div_mul_cancel₀ _ hp, neg_add_cancel]
  have hD : L * M.toBlocks₁₂ + M.toBlocks₂₂ = (update M).val := by
    ext i j
    simp only [Matrix.add_apply, mul_apply, Fintype.sum_unique, update_entry]
    change -(M (rest i) top / M top top) * M top (rest j) + M (rest i) (rest j) = _
    ring
  have hm : fromBlocks 1 0 L 1 * M =
      fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 (update M).val := by
    conv_lhs => rhs; rw [← fromBlocks_toBlocks M]
    rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, hC, hD]
  have hd := congrArg det hm
  rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, det_one,
    one_mul, one_mul, det_unique M.toBlocks₁₁] at hd
  change |M top top| * (next (update M).val).val = _
  rw [ih, hd, abs_mul]
  rfl

private theorem swap_abs (M : Sq ι) (i j : ι) :
    |(M.submatrix (Equiv.swap i j) id).det| = |M.det| := by
  rw [det_permute, Equiv.Perm.sign_swap']
  split <;> simp

private theorem elim_correct (n : ℕ) (M : Sq (Fin n)) :
    (elim n M).val = |M.det| := by
  induction n with
  | zero => simp [elim, det_isEmpty]
  | succ n ih =>
    rw [elim, ← det_reindex_self (splitIndex n) M]
    generalize reindex (splitIndex n) (splitIndex n) M = A
    unfold pivot
    split
    · rename_i h
      dsimp only
      split
      · rename_i hr
        let r := (Finset.univ.filter fun i => A (rest i) top ≠ 0).min' hr
        have hn : A (rest r) top ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hr)).2
        rw [step_correct _ _ ih, swap_abs]
        simpa only [submatrix_apply, Equiv.swap_apply_left, id_eq] using hn
      · rename_i hr
        have hz : ∀ i, A i top = 0 := by
          rintro (⟨⟩ | i)
          · exact h
          · by_contra hi
            exact hr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        rw [det_eq_zero_of_column_eq_zero top hz, abs_zero]
    · exact step_correct _ _ ih (by assumption)

variable {n : ℕ}

private def first (s : Sides n) : Sq (More (More (Fin n))) :=
  (cm s).submatrix (Equiv.swap top (rest top)) id

private def secondM (s : Sides n) := (update (first s)).val

private def negGram (s : Sides n) : Sq (Fin n) :=
  fun i j => s (rest i) (rest j) - s top (rest j) - s (rest i) top

private theorem first_piv (s : Sides n) : first s top top = 1 := by
  simp [first, cm, fromBlocks, top, rest]

private theorem second_piv (s : Sides n) : secondM s top top = 1 := by
  rw [secondM, update_entry, first_piv]
  simp [first, cm, fromBlocks, top, rest]

private theorem trailing (s : Sides n) (hs : s top top = 0) :
    (update (secondM s)).val = negGram s := by
  ext i j
  rw [update_entry, second_piv]
  simp only [secondM, update_entry, first_piv]
  simp [first, cm, fromBlocks, top, rest, Equiv.swap_apply_def, negGram] at hs ⊢
  simp [hs]

private theorem base_correct (s : Sides n) : (baseline s).val = |(cm s).det| := by
  change (step (first s) (fun D => step D (elim n))).val = _
  change |first s top top| * (step (secondM s) (elim n)).val = _
  rw [step_correct _ _ (elim_correct n) (by rw [second_piv]; norm_num)]
  have h := step_correct (first s) (fun D => ⟨|D.det|, 0⟩) (fun _ => rfl)
    (by rw [first_piv]; norm_num)
  rw [first, swap_abs] at h
  exact h

omit [DecidableEq ι] in
private theorem update_cost (A : Sq (More ι)) :
    (update A).ops = Fintype.card ι + Fintype.card ι * (Fintype.card ι * 2) := by
  simp [update, bindR, tab, times, divide, minus]

private theorem same (s : Sides n) (hs : s top top = 0) :
    (fast s).val = (baseline s).val ∧ (fast s).ops < (baseline s).ops := by
  constructor
  · change (elim n (negGram s)).val = |first s top top| *
      (|secondM s top top| * (elim n (update (secondM s)).val).val)
    rw [trailing s hs, first_piv, second_piv, abs_one, one_mul, one_mul]
  · have hf : (fast s).ops = n * (n * 2) + (elim n (negGram s)).ops := by
      unfold fast
      change (tab fun i => tab fun j =>
        bindR (minus (s (rest i) (rest j)) (s top (rest j))) fun x =>
          minus x (s (rest i) top)).ops + (elim n (negGram s)).ops = _
      simp [tab, bindR, minus]
    rw [hf]
    change _ < (update (first s)).ops +
      ((update (secondM s)).ops + ((elim n (update (secondM s)).val).ops + 1) + 1)
    rw [trailing s hs, update_cost (secondM s), Fintype.card_fin]
    omega

private theorem score (p : Points n) :
    (fast (sides p)).val = |(-2 : ℝ)^n| *
      (gram ℝ (fun i => p (rest i) - p top)).det := by
  have he : negGram (sides p) = (-2 : ℝ) • gram ℝ (fun i => p (rest i) - p top) := by
    ext i j
    simp only [negGram, sides, gram, Matrix.smul_apply, of_apply,
      dist_comm (p top), dist_eq_norm]
    rw [show p (rest i) - p (rest j) = (p (rest i) - p top) - (p (rest j) - p top)
      by abel, norm_sub_sq_real (p (rest i) - p top)]
    simp only [smul_eq_mul]
    ring
  change (elim n (negGram (sides p))).val = _
  rw [elim_correct, he, det_smul, Fintype.card_fin, abs_mul,
    abs_of_nonneg (posSemidef_gram ℝ (fun i => p (rest i) - p top)).det_nonneg]

end
end OMA.S_mo_293189_c2

open OMA.S_mo_293189_c2
theorem OMA.solution : type_of% @OMA.S_mo_293189_c2.main := by
  intro n p q
  have hp := same (sides p) (by simp [sides])
  have hq := same (sides q) (by simp [sides])
  refine ⟨base_correct _, hp.1, ?_, ?_⟩
  · change (fast (sides p)).val < (fast (sides q)).val ↔ _
    rw [score, score, mul_lt_mul_iff_right₀ (by positivity), vol, vol,
      div_lt_div_iff_of_pos_right (by positivity)]
    symm
    exact Real.sqrt_lt_sqrt_iff (posSemidef_gram ℝ (fun i => p (rest i) - p top)).det_nonneg
  · simp only [compareBy, bindR, add_zero]
    exact Nat.add_lt_add hp.2 hq.2
