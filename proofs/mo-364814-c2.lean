import OMAStatements.S_mo_364814_c2

-- Credit: @bigdegenenergy (two-variable counterexample, PR #425327)
-- Credit: @mjkang-estrella with Claude Opus 5.6 (corrected formulation)
-- Source: https://mathoverflow.net/questions/364814
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5d04ecbb85c1f6f6f4102bf3d0acc9c70661bd2c/proofs/mo-364814-c2.lean

open OMA.S_mo_364814_c2 MvPolynomial

noncomputable section

private def tt : RX 2 := MvPolynomial.C Polynomial.X

private def xx : RX 2 := MvPolynomial.X 0

private def ee : RX 2 →+* ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.evalRingHom 0) (fun _ => 0)

private def dd (i : Fin 2) : Der 2 := MvPolynomial.pderiv i

private def mm : Matrix (Fin 2) (Fin 2) (RX 2) :=
  !![tt, 0; xx, tt]

private lemma et : ee tt = 0 := by simp [ee, tt]

private lemma exx : ee xx = 0 := by simp [ee, xx]

private lemma dt : dd 0 tt = 0 := by simp [dd, tt]

private lemma dx : dd 0 xx = 1 := by simp [dd, xx]

private lemma row0 : rowDer mm 0 = tt • dd 0 := by
  simp [rowDer, Fin.sum_univ_two, mm, dd]

private lemma row1 : rowDer mm 1 = xx • dd 0 + tt • dd 1 := by
  simp [rowDer, Fin.sum_univ_two, mm, dd]

private lemma row_repr (D : Der 2) (hD : D ∈ rowModule mm) :
    ∃ a b : RX 2, D = a • rowDer mm 0 + b • rowDer mm 1 := by
  unfold rowModule at hD
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (RX 2)).mp hD
  exact ⟨c 0, c 1, by simpa only [Fin.sum_univ_two] using hc.symm⟩

private lemma action (a b p : RX 2) :
    (a • rowDer mm 0 + b • rowDer mm 1) p =
      a * (tt * dd 0 p) + b * (xx * dd 0 p + tt * dd 1 p) := by
  simp [row0, row1, mul_add]

private def ff : RX 2 →+ ℂ := ee.toAddMonoidHom.comp (dd 0).toLinearMap.toAddMonoidHom

private lemma step (a b p : RX 2) :
    ff ((a • rowDer mm 0 + b • rowDer mm 1) p) = ee b * ff p := by
  simp [ff, action, Derivation.leibniz, et, exx, dt, dx, mul_comm]

private lemma iterate_step (a b : RX 2) (k : ℕ) :
    ff ((fun p : RX 2 => (a • rowDer mm 0 + b • rowDer mm 1) p)^[k] xx) =
      (ee b)^k := by
  induction k with
  | zero => simp [ff, dx]
  | succ k ih =>
    rw [Function.iterate_succ_apply', step, ih, pow_succ']

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364814_c2.main) := by
  intro h
  have hdet : ∃ r : R, r ≠ 0 ∧ mm.det = MvPolynomial.C r := by
    refine ⟨Polynomial.X * Polynomial.X, mul_ne_zero Polynomial.X_ne_zero Polynomial.X_ne_zero, ?_⟩
    simp [Matrix.det_fin_two, mm, tt]
  obtain ⟨C, hC, hs⟩ := h 2 mm hdet
  -- Both the value and the first x-derivative of D(x) vanish at the origin.
  have vanish : ∀ D ∈ Submodule.span (RX 2) ((C : Set (Der 2)) ∩ (rowModule mm : Set (Der 2))),
      ee (D xx) = 0 ∧ ff (D xx) = 0 := by
    intro D hD
    induction hD using Submodule.span_induction with
    | mem D hD =>
      have hn := hC D hD.1
      obtain ⟨a, b, rfl⟩ := row_repr D hD.2
      obtain ⟨k, hk⟩ := hn xx
      have hz := iterate_step a b k
      rw [hk, map_zero] at hz
      exact ⟨by simp [action, et, exx], by rw [step, eq_zero_of_pow_eq_zero hz.symm, zero_mul]⟩
    | zero => simp
    | add D E _ _ hD hE => simp [hD.1, hD.2, hE.1, hE.2]
    | smul a D _ hD =>
      have hf : ee (dd 0 (D xx)) = 0 := hD.2
      simp [ff, Derivation.leibniz, hD.1, hf]
  rw [hs] at vanish
  have hone : ff (rowDer mm 1 xx) = 1 := by
    simpa [ff, dx] using step 0 1 xx
  exact one_ne_zero (hone.symm.trans (vanish _ (Submodule.subset_span ⟨1, rfl⟩)).2)

end
