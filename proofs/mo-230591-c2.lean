import OMAStatements.S_mo_230591_c2

open OMA.S_mo_230591_c2

private theorem solveCoordinates {d : ℕ}
    (g : Param d → Matrix (Fin d) (Fin d) ℝ) (p : Param d)
    (hg : (g p).PosDef) (B : Fin d → Fin d → Param d)
    (hs : ∀ i j, B i j = B j i)
    (hd : ∀ i j l, fderiv ℝ (fun q => g q j l) p (Pi.single i 1) =
      B i j l + B i l j) (Γ : Fin d → Fin d → Param d) :
    IsChristoffel g p Γ ↔ ∀ i j, Γ i j = ((g p)⁻¹).mulVec (B i j) := by
  have hu : IsUnit (g p).det := isUnit_iff_ne_zero.mpr (ne_of_gt hg.det_pos)
  constructor
  · rintro ⟨ht, hc⟩ i j
    have eq : (g p).mulVec (Γ i j) = B i j := by
      funext l
      have a := hc i j l
      have b := hc j i l
      have c := hc l i j
      rw [hd] at a
      rw [hd, hs j i, ht j i] at b
      rw [hd, hs l i, hs l j, ht l i, ht l j] at c
      linarith only [a, b, c]
    rw [← eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  · intro h
    constructor
    · intro i j
      rw [h i j, h j i, hs i j]
    · intro i j l
      rw [hd, h i j, h i l, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, Matrix.one_mulVec]

theorem OMA.solution : type_of% @OMA.S_mo_230591_c2.main := by
  intro H _ _ _ R hR k _ d U hU _ F _ _ hF hlin p hp
  have hpos : (metric R F p).PosDef := by
    have eq : metric R F p = Matrix.gram ℝ (frame F p) := by
      ext i j
      exact hR.pairing _ _
    rw [eq]
    exact Matrix.posDef_gram_of_linearIndependent (hlin p hp)
  have smooth := hF.contDiffAt (hU.mem_nhds hp)
  have symm := smooth.isSymmSndFDerivAt (by simp)
  refine ⟨hpos, solveCoordinates (metric R F) p hpos
    (fun i j l => energy (R (frame F p l)) (R (second F p i j))) ?_ ?_⟩
  · intro i j
    have e : second F p i j = second F p j i := symm _ _
    rw [e]
  · intro i j l
    have hD := (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hv (a : Fin d) : HasFDerivAt (fun q => frame F q a)
        ((fderiv ℝ (fderiv ℝ F) p).flip (Pi.single a 1)) p := by
      simpa [frame] using hD.hasFDerivAt.clm_apply
        (hasFDerivAt_const (𝕜 := ℝ) (Pi.single a (1 : ℝ)) p)
    simp only [metric, Matrix.of_apply, hR.pairing]
    rw [((hv j).inner ℝ (hv l)).fderiv]
    change inner ℝ (frame F p j) (second F p i l) +
      inner ℝ (second F p i j) (frame F p l) = _
    rw [add_comm, real_inner_comm (frame F p l) (second F p i j)]
