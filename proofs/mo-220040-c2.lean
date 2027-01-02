import OMAStatements.S_mo_220040_c2
open OMA.S_mo_220040_c2 Matrix NormedSpace
open scoped Matrix.Norms.Operator

private noncomputable def coords : Mat →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A i := (A i.castSucc i.castSucc).im
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem onto (y : Fin 3 → ℝ) : ∃ X ∈ su4, coords X = y := by
  let d : Fin 4 → ℂ := ![y 0 * Complex.I, y 1 * Complex.I, y 2 * Complex.I,
    -((y 0 : ℂ) * Complex.I + y 1 * Complex.I + y 2 * Complex.I)]
  refine ⟨diagonal d, ⟨?_, ?_⟩, ?_⟩
  · ext i j : 1
    by_cases hij : i = j
    · subst j
      fin_cases i <;> simp [d]
      ring
    · simp [hij, Ne.symm hij]
  · simp [trace_diagonal, Fin.sum_univ_succ, d]
  · funext i
    fin_cases i <;> simp [coords, d, Fin.castSucc]

private theorem expSU (X : Mat) (hx : X ∈ su4) :
    exp X ∈ specialUnitaryGroup (Fin 4) ℂ := by
  refine mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · change exp X ∈ unitary Mat
    have hstar : star (exp X) = exp (-X) :=
      (Matrix.exp_conjTranspose X).symm.trans (congrArg exp hx.1)
    rw [Unitary.mem_iff, hstar, ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, neg_add_cancel,
      add_neg_cancel, exp_zero, and_self_iff]
  have hh : IsHermitian (Complex.I • X) := by
    change star (Complex.I • X) = _
    simp [star_smul, hx.1]
  obtain ⟨U, d, hd⟩ : ∃ (U : unitary Mat) (d : Fin 4 → ℂ),
      X = Unitary.conjStarAlgAut ℂ Mat U (diagonal d) := by
    refine ⟨hh.eigenvectorUnitary, (-Complex.I) • (RCLike.ofReal ∘ hh.eigenvalues), ?_⟩
    rw [diagonal_smul, map_smul, ← hh.spectral_theorem, smul_smul]
    simp
  have ht := hx.2
  rw [hd, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, trace_diagonal] at ht
  let u : Matˣ := ⟨U, star (U : Mat), U.property.2, U.property.1⟩
  have hc : exp X = (U : Mat) * exp (diagonal d) * star (U : Mat) := by
    rw [hd]
    exact Matrix.exp_units_conj u (diagonal d)
  rw [hc, det_mul, det_mul, mul_comm _ (det (star (U : Mat))),
    ← mul_assoc, ← det_mul, Unitary.coe_star_mul_self, det_one, one_mul, exp_diagonal,
    det_diagonal, Pi.exp_def, ← exp_sum, ht, exp_zero]

theorem OMA.solution : type_of% @OMA.S_mo_220040_c2.main := by
  intro a b ha hb _hgen
  have h (t : ℝ) : exp (a + t • b) ∈ specialUnitaryGroup (Fin 4) ℂ := by
    apply expSU
    exact ⟨by simp [star_add, star_smul, ha.1, hb.1, add_comm], by simp [ha.2, hb.2]⟩
  have hu (w : Params) : V a b w ∈ specialUnitaryGroup (Fin 4) ℂ :=
    Submonoid.mul_mem _ (h _) (h _)
  refine ⟨hu, ?_, Set.eq_univ_of_forall fun w => ?_⟩
  · have hd (i : Fin 2) : Differentiable ℝ (fun w : Params => exp (a + w i • b)) := by
      have de : Differentiable ℝ (exp : Mat → Mat) :=
        fun x => (exp_analytic (𝕂 := ℝ) x).differentiableAt
      have dg : Differentiable ℝ (fun w : Params => a + w i • b) := by fun_prop
      exact de.comp dg
    exact (hd 1).mul (hd 0)
  · change ∃ X ∈ su4, ∀ v : Params, fderiv ℝ (V a b) w v ≠ V a b w * X
    by_contra! hs
    let L := coords.comp ((LinearMap.mul ℝ Mat (star (V a b w))).comp
      (fderiv ℝ (V a b) w).toLinearMap)
    have surj : Function.Surjective L := by
      intro y
      obtain ⟨X, hx, rfl⟩ := onto y
      obtain ⟨v, hv⟩ := hs X hx
      have he : star (V a b w) * V a b w = 1 := (hu w).1.1
      refine ⟨v, ?_⟩
      change coords (star (V a b w) * fderiv ℝ (V a b) w v) = _
      rw [hv, ← mul_assoc, he, one_mul]
    have := LinearMap.finrank_le_finrank_of_surjective surj
    simp [Params] at this
