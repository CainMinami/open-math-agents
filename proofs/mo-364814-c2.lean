import OMAStatements.S_mo_364814_c2

open OMA.S_mo_364814_c2
open MvPolynomial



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
  induction hD using Submodule.span_induction with
  | mem D h =>
    obtain ⟨i, rfl⟩ := h
    fin_cases i
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add D E _ _ hD hE =>
    obtain ⟨a, b, rfl⟩ := hD
    obtain ⟨c, d, rfl⟩ := hE
    exact ⟨a + c, b + d, by simp only [add_smul]; abel⟩
  | smul c D _ hD =>
    obtain ⟨a, b, rfl⟩ := hD
    exact ⟨c * a, c * b, by simp [smul_add, mul_smul]⟩

private lemma action (a b p : RX 2) :
    (a • rowDer mm 0 + b • rowDer mm 1) p =
      a * (tt * dd 0 p) + b * (xx * dd 0 p + tt * dd 1 p) := by
  simp [row0, row1, mul_add]

private def ff (p : RX 2) : ℂ := ee (dd 0 p)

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
  have hgen : ∀ D ∈ ((C : Set (Der 2)) ∩ (rowModule mm : Set (Der 2))),
      ee (D xx) = 0 ∧ ff (D xx) = 0 := by
    intro D hD
    have hn := hC D hD.1
    obtain ⟨a, b, rfl⟩ := row_repr D hD.2
    obtain ⟨k, hk⟩ := hn xx
    have hz := iterate_step a b k
    rw [hk] at hz
    have hb : ee b = 0 := by
      by_contra hnz
      exact (pow_ne_zero k hnz) (by simpa [ff] using hz.symm)
    exact ⟨by simp [action, et, exx], by rw [step, hb, zero_mul]⟩
  have hmem : rowDer mm 1 ∈ Submodule.span (RX 2)
      ((C : Set (Der 2)) ∩ (rowModule mm : Set (Der 2))) := by
    rw [hs]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hz : ∀ D ∈ Submodule.span (RX 2)
      ((C : Set (Der 2)) ∩ (rowModule mm : Set (Der 2))),
      ee (D xx) = 0 ∧ ff (D xx) = 0 := by
    intro D hD
    induction hD using Submodule.span_induction with
    | mem D h => exact hgen D h
    | zero => simp [ff]
    | add D E _ _ hD hE => simp [ff, ← show ee (dd 0 (D xx)) = 0 from hD.2,
        hD.1, hE.1, show ee (dd 0 (E xx)) = 0 from hE.2]
    | smul a D _ hD =>
      have hf : ee (dd 0 (D xx)) = 0 := hD.2
      simp [ff, Derivation.leibniz, hD.1, hf]
  have hf := (hz _ hmem).2
  have hh := step 0 1 xx
  simp [ff, dx] at hh
  change ee (dd 0 (rowDer mm 1 xx)) = 0 at hf
  exact one_ne_zero (hh.symm.trans hf)

end


