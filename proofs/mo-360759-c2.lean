import OMAStatements.S_mo_360759_c2

open Matrix OMA.S_mo_360759_c2

theorem OMA.solution : type_of% @OMA.S_mo_360759_c2.main := by
  intro V _ _ G _
  let h := G.isHermitian_lapMatrix ℝ
  let b := h.eigenvectorBasis
  let f := h.eigenvalues
  have he (x : V → ℝ) : energy G x = x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    rw [energy, ← G.lapMatrix_toLinearMap₂' ℝ x, toLinearMap₂'_apply']
  have hb (j : V) : G.lapMatrix ℝ *ᵥ ⇑(b j) = f j • ⇑(b j) :=
    h.mulVec_eigenvectorBasis j
  refine ⟨b, f, hb, ?_, ?_⟩
  · intro j
    refine ⟨(G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg j, ?_⟩
    rw [he]
    simpa only [star_trivial, RCLike.re_to_real] using (h.eigenvalues_eq j).symm
  intro x
  refine ⟨b.sum_repr x, ?_, ?_⟩
  · rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map]
  have hd : G.lapMatrix ℝ *ᵥ ⇑x = ∑ j, (f j * b.repr x j) • ⇑(b j) := by
    have hx : ⇑x = ∑ j, b.repr x j • ⇑(b j) := by
      simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul] using
        congrArg (fun y : EuclideanSpace ℝ V => y.ofLp) (b.sum_repr x).symm
    change (G.lapMatrix ℝ).mulVecLin ⇑x = _
    rw [hx, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, Matrix.mulVecLin_apply, hb, smul_smul, mul_comm]
  refine ⟨hd, ?_⟩
  rw [he, hd, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hc : ⇑x ⬝ᵥ ⇑(b j) = b.repr x j := by
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_smul, hc, smul_eq_mul, mul_assoc, sq]
