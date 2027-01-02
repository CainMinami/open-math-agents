import OMAStatements.S_mo_363983_c2
open Matrix hiding gram
open OMA.S_mo_363983_c2
private noncomputable def kernel (z : E 1) : ℝ := 1 + if z = 0 then 1 else 0

private noncomputable def grid (i : ℕ) : E 1 := (i : ℝ) • PiLp.single 2 0 (1 : ℝ)

private lemma grid_norm (i j : ℕ) : ‖grid i - grid j‖ = |(i : ℝ) - j| := by
  unfold grid
  rw [← sub_smul, norm_smul, PiLp.norm_single]
  simp

private lemma gap (i j : ℕ) (h : i ≠ j) : 1 ≤ ‖grid i - grid j‖ := by
  rw [grid_norm, le_abs]
  rcases lt_or_gt_of_ne h with hij | hij
  · right
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith
  · left
    have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
    linarith

private lemma psd (n : ℕ) (x : Fin n → E 1) : (gram kernel x).PosSemidef := by
  classical
  have h : (1 : Matrix Unit Unit ℝ).PosSemidef := PosSemidef.one
  have g : (1 : Matrix (E 1) (E 1) ℝ).PosSemidef := PosSemidef.one
  convert (h.submatrix (fun _ : Fin n => ())).add (g.submatrix x) using 1
  ext i j
  simp [gram, kernel, sub_eq_zero, Matrix.one_apply]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363983_c2.main) := by
  intro H
  obtain ⟨K, hK⟩ := H 1 one_pos kernel
    (by intro z; unfold kernel; split <;> norm_num)
    (by intro z; simp [kernel]) psd 1 1 one_pos one_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (K * 2)
  let x : Fin (k+2) → E 1 := fun i => grid i.val
  have sep : ∀ i j, i ≠ j → 1 ≤ ‖x i - x j‖ :=
    fun i j h => gap _ _ (fun e => h (Fin.ext e))
  have att : ∃ i j, i ≠ j ∧ ‖x i - x j‖ = 1 := by
    refine ⟨0, 1, by simp, ?_⟩
    simp [x, grid_norm]
  have hg : gram kernel x = (Matrix.of fun _ _ : Fin (k+2) => (1 : ℝ)) + 1 := by
    ext i j
    by_cases e : i = j
    · subst j; simp [gram, kernel]
    · have ne : x i - x j ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos (sep i j e))
      simp [gram, kernel, ne, e]
  specialize hK _ x sep att ((k : ℝ) + 4) 2
  rw [hg, one_smul] at hK
  let v : Fin (k+2) → ℝ := Pi.single 0 1 - Pi.single 1 1
  have hv : v 0 = 1 := by simp [v]
  have vs : ∑ i, v i = 0 := by simp [v, Finset.sum_sub_distrib, Pi.single_apply]
  have bad := hK ⟨fun _ => 1, by intro e; simpa using congrFun e 0, by
    ext i
    rw [add_mulVec, add_mulVec, one_mulVec]
    simp [mulVec, dotProduct]
    ring⟩ ⟨v, by intro e; simp [e] at hv, by
    ext i
    rw [add_mulVec, add_mulVec, one_mulVec]
    simp [mulVec, dotProduct, vs]
    ring⟩
  rw [abs_of_pos (by positivity : 0 < (k : ℝ) + 4), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at bad
  linarith
