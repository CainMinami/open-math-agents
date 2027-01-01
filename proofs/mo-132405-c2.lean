import OMAStatements.S_mo_132405_c2

/-!
The block argument adapts the Apache-2.0 proof of mo-132405 by
@AndrewG179, @hamehrabi and @science-prince (Left to Solve contributors).
Here we derive the decomposition and handle every nonnegative weight,
including zero, before optimizing over the entire graph family.
-/
open Matrix OMA.S_mo_132405_c2

private theorem optimal {n : ℕ} {c : Bool} (k : Fin (n+1)) (hk : 0 < k.val)
    (G : Family n c) (w : ℝ) (hw : 0 ≤ w) :
    IsLeast {v | block k G w v} (w * score k G) := by
  classical
  have H : (lap G).IsHermitian := G.val.isHermitian_lapMatrix ℝ
  let U : Matrix (Fin n) (Fin n) ℝ := H.eigenvectorUnitary.val
  have hu : Uᵀ * U = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self H.eigenvectorUnitary
  have hv : U * Uᵀ = 1 := by
    have h : U * star U = 1 := H.eigenvectorUnitary.property.2
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  let m := Fintype.card (Fin n)
  have hm : m = n := Fintype.card_fin _
  let e : Fin m ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let d : Fin m → ℝ := fun i => w * H.eigenvalues₀ i
  have hd : Antitone d := fun _ _ h =>
    mul_le_mul_of_nonneg_left (H.eigenvalues₀_antitone h) hw
  let D : Fin n → ℝ := fun i => d (e.symm i)
  have he : w • lap G = U * diagonal D * Uᵀ := by
    have h : lap G = U * diagonal H.eigenvalues * Uᵀ := by
      simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, U, Function.comp_def] using H.spectral_theorem
    change w • lap G = U * diagonal (w • H.eigenvalues) * Uᵀ
    rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, ← h]
  have value : w * score k G = ∑ i : Fin m, if i.val < k.val then d i else 0 := by
    unfold score
    rw [Finset.mul_sum]
    simp only [mul_ite, mul_zero]
    rfl
  rw [value]
  unfold block
  -- Parametrize every feasible Z by its matrix in the eigenbasis.
  have onto : Function.Surjective fun W : Matrix (Fin n) (Fin n) ℝ => U * W * Uᵀ := by
    intro Z
    refine ⟨Uᵀ * Z * U, ?_⟩
    change U * (Uᵀ * Z * U) * Uᵀ = Z
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, one_mul, Matrix.mul_assoc, hv, mul_one]
  conv =>
    enter [1, 1, v, 1, t]
    rw [onto.exists]
  have unit : IsUnit U := ⟨⟨U, Uᵀ, hv, hu⟩, rfl⟩
  have ps (W : Matrix (Fin n) (Fin n) ℝ) : (U * W * Uᵀ).PosSemidef ↔ W.PosSemidef :=
    by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
         (unit.posSemidef_star_right_conjugate_iff (x := W))
  have shift (W : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
      U * W * Uᵀ + t • 1 - w • lap G = U * (W + t • 1 - diagonal D) * Uᵀ := by
    simp [he, mul_sub, sub_mul, mul_add, add_mul, hv]
  have tr (W : Matrix (Fin n) (Fin n) ℝ) : (U * W * Uᵀ).trace = W.trace := by
    rw [trace_mul_cycle, hu, one_mul]
  simp only [shift, ps, tr]
  let j : Fin m := ⟨k.val - 1, by omega⟩
  have count (t : ℝ) : (∑ i : Fin m, if i.val < k.val then t else 0) = k.val * t := by
    have h : (Finset.univ.filter fun i : Fin m => i.val < k.val) = Finset.Iic j := by
      ext i
      simp [Fin.le_def, j]
      omega
    simp [Finset.sum_ite, h, Fin.card_Iic, j, Nat.sub_add_cancel hk]
  constructor
  · let z : Fin n → ℝ := fun i => max (D i - d j) 0
    refine ⟨d j, diagonal z, PosSemidef.diagonal (fun i => le_max_right _ _), ?_, ?_⟩
    · rw [smul_one_eq_diagonal, diagonal_add, diagonal_sub]
      exact PosSemidef.diagonal fun i =>
        sub_nonneg.mpr (sub_le_iff_le_add.mp (le_max_left (D i - d j) 0))
    · rw [trace_diagonal, ← e.sum_comp z, ← count, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i.val < k.val
      · have hij : i ≤ j := by change i.val ≤ k.val - 1; omega
        simp [h, z, D, max_eq_left (sub_nonneg.mpr (hd hij))]
      · have hij : j ≤ i := by change k.val - 1 ≤ i.val; omega
        simp [h, z, D, max_eq_right (sub_nonpos.mpr (hd hij))]
  · rintro _ ⟨t, W, hW, hS, rfl⟩
    rw [← count, Matrix.trace, ← e.sum_comp, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hi := hS.diag_nonneg (i := e i)
    simp [D] at hi
    by_cases h : i.val < k.val <;> simp [h] <;> linarith [hW.diag_nonneg (i := e i)]

theorem OMA.solution : type_of% @OMA.S_mo_132405_c2.main := by
  classical
  intro n c inst h k hk
  obtain ⟨A, _, ha⟩ := Finset.exists_min_image Finset.univ
    (score (c := c) k) (Finset.univ_nonempty)
  obtain ⟨B, _, hb⟩ := Finset.exists_max_image Finset.univ
    (score (c := c) k) (Finset.univ_nonempty)
  constructor
  · refine ⟨A, fun G => ha G (Finset.mem_univ _), ?_, ?_⟩
    · let w : Family n c → ℝ := fun G => if G = A then 1 else 0
      have hw (G) : 0 ≤ w G := by unfold w; split <;> simp
      refine ⟨w, fun G => w G * score k G, hw, ?_, fun G => (optimal k hk G _ (hw G)).1, ?_⟩
      · simp [w]
      · simp [w, ite_mul]
    · rintro _ ⟨w, v, hw, hs, hf, rfl⟩
      calc
        score k A = ∑ G, w G * score k A := by rw [← Finset.sum_mul, hs, one_mul]
        _ ≤ ∑ G, v G := Finset.sum_le_sum fun G hG =>
          (mul_le_mul_of_nonneg_left (ha G hG) (hw G)).trans
            ((optimal k hk G _ (hw G)).2 (hf G))
  · have ho (G : Family n c) : IsLeast {v | block k G 1 v} (score k G) := by
      simpa only [one_mul] using optimal k hk G 1 zero_le_one
    refine ⟨B, fun G => hb G (Finset.mem_univ _), ?_, ?_⟩
    · exact fun G => ⟨_, hb G (Finset.mem_univ _), (ho G).1⟩
    · intro r hr
      obtain ⟨v, hv, hB⟩ := hr B
      exact ((ho B).2 hB).trans hv
