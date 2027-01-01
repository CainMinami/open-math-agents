import OMAStatements.S_mo_192291_c2

open Matrix OMA.S_mo_192291_c2
open scoped Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem unitDiag {M : Matrix ι ι ℝ} (h : M.PosSemidef)
    (hd : ∀ i, M i i = 1) : M.det ≤ 1 := by
  have ht : (∑ i, h.1.eigenvalues i) = ∑ _i : ι, (1 : ℝ) := by
    simpa [trace, diag_apply, hd] using h.1.trace_eq_sum_eigenvalues.symm
  rw [h.1.det_eq_prod_eigenvalues]
  calc
    _ ≤ ∏ i, Real.exp (h.1.eigenvalues i - 1) := by
      apply Finset.prod_le_prod
      · intro i _
        simpa using h.eigenvalues_nonneg i
      · intro i _
        simpa using Real.add_one_le_exp (h.1.eigenvalues i - 1)
    _ = 1 := by rw [← Real.exp_sum, Finset.sum_sub_distrib, ht, sub_self, Real.exp_zero]

private theorem hadamard {M : Matrix ι ι ℝ} (h : M.PosDef) :
    M.det ≤ ∏ i, M i i := by
  let r := fun i => (Real.sqrt (M i i))⁻¹
  have hr (i : ι) : r i * r i = (M i i)⁻¹ := by
    rw [show r i = _ from rfl, ← mul_inv, ← sq, Real.sq_sqrt h.diag_pos.le]
  have hs := h.posSemidef.mul_mul_conjTranspose_same (diagonal r)
  rw [show (diagonal r)ᴴ = diagonal r by ext i j; by_cases e : i = j <;> simp [e, eq_comm]] at hs
  have he := unitDiag hs (by
    intro i
    rw [mul_diagonal, diagonal_mul, mul_right_comm, hr, inv_mul_cancel₀ h.diag_pos.ne'])
  rw [det_mul, det_mul, det_diagonal, mul_right_comm, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl (fun i _ => hr i), Finset.prod_inv_distrib] at he
  exact (inv_mul_le_iff₀ (Finset.prod_pos fun i _ => h.diag_pos)).mp he |>.trans (mul_one _).le

private theorem strictSwap (d w : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hw : ∀ i, 0 < w i)
    (i j : ι) (hij : d i < d j) (hwj : w j < w i) :
    (∏ k, (1 + d k * w k)) < fiedlerUpper d w := by
  have hne : j ≠ i := fun e => hij.ne (congrArg d e.symm)
  let s := (Finset.univ.erase i).erase j
  have split (f : ι → ℝ) : (∏ k, f k) = f i * f j * ∏ k ∈ s, f k := by
    rw [mul_assoc, show s = (Finset.univ.erase i).erase j from rfl,
      Finset.mul_prod_erase _ _ (by simp [hne]), Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  apply lt_of_lt_of_le _ (Finset.le_sup'
    (fun p : Equiv.Perm ι => ∏ k, (1 + d k * w (p k))) (Finset.mem_univ (Equiv.swap i j)))
  have rest : (∏ k ∈ s, (1 + d k * w (Equiv.swap i j k))) =
      ∏ k ∈ s, (1 + d k * w k) := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [s] at hk
    rw [Equiv.swap_apply_of_ne_of_ne hk.2 hk.1]
  rw [split, split (fun k => 1 + d k * w (Equiv.swap i j k)), rest,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  apply mul_lt_mul_of_pos_right
  · nlinarith only [mul_pos (sub_pos.mpr hij) (sub_pos.mpr hwj)]
  · exact Finset.prod_pos fun k _ => add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hd k) (hw k).le)

private theorem weightedBound {K : Matrix ι ι ℝ} (h : K.PosSemidef)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (K * diagonal w + 1).det ≤ ∏ i, (1 + K i i * w i) := by
  let v := fun i => (w i)⁻¹
  have hv : (diagonal v).PosDef := PosDef.diagonal (fun i => inv_pos.mpr (hw i))
  have eq : (K + diagonal v) * diagonal w = K * diagonal w + 1 := by
    rw [add_mul, diagonal_mul_diagonal, show (fun i => v i * w i) = (fun _ => 1) from
      funext fun i => inv_mul_cancel₀ (hw i).ne', diagonal_one]
  rw [← eq, det_mul, det_diagonal]
  refine (mul_le_mul_of_nonneg_right (hadamard (PosDef.posSemidef_add h hv))
    (Finset.prod_nonneg fun i _ => (hw i).le)).trans_eq ?_
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Matrix.add_apply, diagonal_apply_eq, add_mul, show v i * w i = 1 from inv_mul_cancel₀ (hw i).ne',
    add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_192291_c2.main := by
  intro n m A B w ha hb hw d U D
  constructor
  · exact weightedBound (ha.kronecker hb) w hw
  intro ea eb
  constructor
  · have ek : A ⊗ₖ B = diagonal d := by
      calc
        _ = diagonal A.diag ⊗ₖ diagonal B.diag := congrArg₂ (· ⊗ₖ ·) ea eb
        _ = _ := diagonal_kronecker_diagonal _ _
    dsimp only [D, U]
    rw [ek, diagonal_mul_diagonal, ← diagonal_one, diagonal_add, det_diagonal]
    exact Finset.prod_congr rfl fun i _ => add_comm _ _
  · exact strictSwap d w (fun i => mul_nonneg ha.diag_nonneg hb.diag_nonneg) hw
