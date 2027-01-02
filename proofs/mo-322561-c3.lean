import OMAStatements.S_mo_322561_c3

/-!
Proof that the four-chart polynomial atlas defined in `OMA.S_mo_322561_c3` gives
an explicit biregular Enriques (fixed-point-free) involution on the complex
Fermat quartic surface `x⁴ + y⁴ + z⁴ + w⁴ = 0`.
-/

namespace OMA.P_mo_322561_c3

open OMA.S_mo_322561_c3 MvPolynomial

private lemma hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
private lemma hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
private lemma hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3]; simp
private lemma hI5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, hI4]; ring
private lemma hI6 : Complex.I ^ 6 = -1 := by
  rw [show Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 by ring, Complex.I_sq]; norm_num

private lemma sqrt2_sq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
  have h : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

private lemma sqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h
  have h2 := sqrt2_sq
  rw [h] at h2
  norm_num at h2

private lemma e8_sq : e8 ^ 2 = Complex.I := by
  unfold e8
  rw [div_pow, sqrt2_sq]
  have hnum : (1 + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; rw [hI2]; ring
  rw [hnum]
  ring

private lemma e8_three : e8 ^ 3 = Complex.I * e8 := by
  rw [pow_succ, e8_sq]

private lemma e8_four : e8 ^ 4 = -1 := by
  calc e8 ^ 4 = (e8 ^ 2) ^ 2 := by ring
    _ = Complex.I ^ 2 := by rw [e8_sq]
    _ = -1 := hI2

private lemma Tmat_mul_TinvMat : Tmat * TinvMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Tmat, TinvMat, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals ((try ring_nf); (try simp only [e8_sq]); (try ring_nf); (try simp only [hI3, hI2]); try ring)

private lemma TinvMat_mul_Tmat : TinvMat * Tmat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Tmat, TinvMat, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals ((try ring_nf); (try simp only [e8_sq]); (try ring_nf); (try simp only [hI3, hI2]); try ring)

private lemma Tinv_T (v : Fin 4 → ℂ) : TinvMat.mulVec (Tmat.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, TinvMat_mul_Tmat, Matrix.one_mulVec]

private lemma T_Tinv (u : Fin 4 → ℂ) : Tmat.mulVec (TinvMat.mulVec u) = u := by
  rw [Matrix.mulVec_mulVec, Tmat_mul_TinvMat, Matrix.one_mulVec]

private lemma Tmat_mulVec_eq_zero (v : Fin 4 → ℂ) : Tmat.mulVec v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have := congrArg (TinvMat.mulVec) h
    rw [Tinv_T, Matrix.mulVec_zero] at this
    exact this
  · intro h; rw [h, Matrix.mulVec_zero]

private lemma TinvMat_mulVec_eq_zero (u : Fin 4 → ℂ) : TinvMat.mulVec u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have := congrArg (Tmat.mulVec) h
    rw [T_Tinv, Matrix.mulVec_zero] at this
    exact this
  · intro h; rw [h, Matrix.mulVec_zero]

private lemma Tmat_mulVec_ne_zero (v : Fin 4 → ℂ) : Tmat.mulVec v ≠ 0 ↔ v ≠ 0 :=
  (Tmat_mulVec_eq_zero v).not

private lemma TinvMat_mulVec_ne_zero (u : Fin 4 → ℂ) : TinvMat.mulVec u ≠ 0 ↔ u ≠ 0 :=
  (TinvMat_mulVec_eq_zero u).not

/-! Part 1: Homogeneity of the four polynomial charts -/

private lemma isHomogeneous_finset_prod {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 4) ℂ) (d : ι → ℕ)
    (hg : ∀ i ∈ s, (g i).IsHomogeneous (d i)) :
    (∏ i ∈ s, g i).IsHomogeneous (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isHomogeneous_one (Fin 4) ℂ)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private lemma isHomogeneous_aeval_deg_one {f : Fin 4 → MvPolynomial (Fin 4) ℂ}
    (hf : ∀ j, (f j).IsHomogeneous 1) {p : MvPolynomial (Fin 4) ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    (aeval f p).IsHomogeneous d := by
  classical
  rw [p.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ (fun m hm => ?_)
  have hm_deg : ∑ j ∈ m.support, m j = d := by
    have hcoeff : p.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hdeg := hp hcoeff
    simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
  rw [aeval_monomial]
  have hprod : (∏ j ∈ m.support, (f j) ^ (m j)).IsHomogeneous (∑ j ∈ m.support, m j) := by
    refine isHomogeneous_finset_prod m.support (fun j => (f j) ^ (m j)) (fun j => m j) ?_
    intro j _
    simpa [one_mul] using (hf j).pow (m j)
  rw [Finsupp.prod, hm_deg] at *
  simpa [Algebra.smul_def, MvPolynomial.algebraMap_eq] using hprod.C_mul (p.coeff m)

private lemma isHomogeneous_linU (j : Fin 4) : (linU j).IsHomogeneous 1 := by
  unfold linU
  refine IsHomogeneous.sum _ _ _ (fun l _ => ?_)
  exact (isHomogeneous_X ℂ l).C_mul (Tmat j l)

private lemma isHomogeneous_polyA : polyA.IsHomogeneous 4 := by
  unfold polyA
  refine IsHomogeneous.C_mul ?_ _
  refine IsHomogeneous.add ?_ ?_
  · exact ((isHomogeneous_X ℂ 0).pow 3).mul (isHomogeneous_X ℂ 2)
  · exact ((isHomogeneous_X ℂ 1).pow 3).mul (isHomogeneous_X ℂ 3)

private lemma isHomogeneous_polyC : polyC.IsHomogeneous 4 := by
  unfold polyC
  refine IsHomogeneous.C_mul ?_ _
  refine IsHomogeneous.add ?_ ?_
  · exact (isHomogeneous_X ℂ 0).mul ((isHomogeneous_X ℂ 2).pow 3)
  · exact (isHomogeneous_X ℂ 1).mul ((isHomogeneous_X ℂ 3).pow 3)

private lemma isHomogeneous_polyCtilde : polyCtilde.IsHomogeneous 2 := by
  unfold polyCtilde
  refine IsHomogeneous.sub ?_ ?_
  · exact (((isHomogeneous_X ℂ 2).C_mul 3).mul (isHomogeneous_X ℂ 3))
  · refine IsHomogeneous.C_mul ?_ _
    exact ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 3)).add
      ((isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 2))

private lemma isHomogeneous_polyAtilde : polyAtilde.IsHomogeneous 2 := by
  unfold polyAtilde
  refine IsHomogeneous.sub ?_ ?_
  · refine IsHomogeneous.C_mul ?_ _
    exact ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 3)).add
      ((isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 2))
  · exact (((isHomogeneous_X ℂ 0).C_mul (3 * Complex.I)).mul (isHomogeneous_X ℂ 1))

private lemma isHomogeneous_polyR1 : polyR1.IsHomogeneous 4 := by
  unfold polyR1
  refine IsHomogeneous.add (IsHomogeneous.sub ?_ ?_) ?_
  · exact (((isHomogeneous_X ℂ 2).pow 4).sub ((isHomogeneous_X ℂ 3).pow 4)).C_mul _
  · exact ((((isHomogeneous_X ℂ 0).mul ((isHomogeneous_X ℂ 2).pow 3)).sub
      ((isHomogeneous_X ℂ 1).mul ((isHomogeneous_X ℂ 3).pow 3)))).C_mul _
  · exact (((((isHomogeneous_X ℂ 0).pow 2).mul ((isHomogeneous_X ℂ 2).pow 2)).sub
      (((isHomogeneous_X ℂ 1).pow 2).mul ((isHomogeneous_X ℂ 3).pow 2)))).C_mul _

private lemma isHomogeneous_polyR2 : polyR2.IsHomogeneous 4 := by
  unfold polyR2
  refine IsHomogeneous.sub (IsHomogeneous.sub ?_ ?_) ?_
  · exact (((isHomogeneous_X ℂ 0).pow 4).sub ((isHomogeneous_X ℂ 1).pow 4)).C_mul _
  · exact (((((isHomogeneous_X ℂ 0).pow 3).mul (isHomogeneous_X ℂ 2)).sub
      (((isHomogeneous_X ℂ 1).pow 3).mul (isHomogeneous_X ℂ 3)))).C_mul _
  · exact (((((isHomogeneous_X ℂ 0).pow 2).mul ((isHomogeneous_X ℂ 2).pow 2)).sub
      (((isHomogeneous_X ℂ 1).pow 2).mul ((isHomogeneous_X ℂ 3).pow 2)))).C_mul _

private lemma isHomogeneous_polyQL1_0 : polyQL1_0.IsHomogeneous 5 := by
  unfold polyQL1_0
  have h1 : (C (3 + 3 * Complex.I) * X 0 ^ 2 * X 2 ^ 3 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    (((isHomogeneous_X ℂ 0).pow 2).C_mul _).mul ((isHomogeneous_X ℂ 2).pow 3)
  have h2 : (C (3 + 3 * Complex.I) * X 0 * X 1 * X 3 ^ 3 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    ((((isHomogeneous_X ℂ 0).C_mul _).mul (isHomogeneous_X ℂ 1)).mul ((isHomogeneous_X ℂ 3).pow 3))
  have h3 : (C 4 * X 0 * X 2 ^ 4 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    (((isHomogeneous_X ℂ 0).C_mul _).mul ((isHomogeneous_X ℂ 2).pow 4))
  have h4 : (C 4 * X 0 * X 3 ^ 4 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    (((isHomogeneous_X ℂ 0).C_mul _).mul ((isHomogeneous_X ℂ 3).pow 4))
  have h5 : (C (6 + 6 * Complex.I) * X 1 ^ 2 * X 2 * X 3 ^ 2 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    (((((isHomogeneous_X ℂ 1).pow 2).C_mul _).mul (isHomogeneous_X ℂ 2)).mul ((isHomogeneous_X ℂ 3).pow 2))
  have h6 : (C 18 * X 1 * X 2 * X 3 ^ 3 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    ((((isHomogeneous_X ℂ 1).C_mul _).mul (isHomogeneous_X ℂ 2)).mul ((isHomogeneous_X ℂ 3).pow 3))
  have h7 : (C (6 - 6 * Complex.I) * X 2 * X 3 ^ 4 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    (((isHomogeneous_X ℂ 2).C_mul _).mul ((isHomogeneous_X ℂ 3).pow 4))
  exact (((((h1.sub h2).sub h3).add h4).sub h5).add h6).sub h7

private lemma isHomogeneous_polyQL1_1 : polyQL1_1.IsHomogeneous 5 := by
  unfold polyQL1_1
  have h1 : (C (6 + 6 * Complex.I) * X 0 ^ 2 * X 2 ^ 2 * X 3 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    (((((isHomogeneous_X ℂ 0).pow 2).C_mul _).mul ((isHomogeneous_X ℂ 2).pow 2)).mul (isHomogeneous_X ℂ 3))
  have h2 : (C (3 + 3 * Complex.I) * X 0 * X 1 * X 2 ^ 3 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    ((((isHomogeneous_X ℂ 0).C_mul _).mul (isHomogeneous_X ℂ 1)).mul ((isHomogeneous_X ℂ 2).pow 3))
  have h3 : (C 18 * X 0 * X 2 ^ 3 * X 3 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    ((((isHomogeneous_X ℂ 0).C_mul _).mul ((isHomogeneous_X ℂ 2).pow 3)).mul (isHomogeneous_X ℂ 3))
  have h4 : (C (3 + 3 * Complex.I) * X 1 ^ 2 * X 3 ^ 3 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    ((((isHomogeneous_X ℂ 1).pow 2).C_mul _).mul ((isHomogeneous_X ℂ 3).pow 3))
  have h5 : (C 4 * X 1 * X 2 ^ 4 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    (((isHomogeneous_X ℂ 1).C_mul _).mul ((isHomogeneous_X ℂ 2).pow 4))
  have h6 : (C 4 * X 1 * X 3 ^ 4 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    (((isHomogeneous_X ℂ 1).C_mul _).mul ((isHomogeneous_X ℂ 3).pow 4))
  have h7 : (C (6 - 6 * Complex.I) * X 2 ^ 4 * X 3 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    ((((isHomogeneous_X ℂ 2).pow 4).C_mul _).mul (isHomogeneous_X ℂ 3))
  exact (((((h1.add h2).sub h3).sub h4).sub h5).add h6).add h7

private lemma isHomogeneous_polyQL2_2 : polyQL2_2.IsHomogeneous 5 := by
  unfold polyQL2_2
  have h1 : (-C 4 * X 0 ^ 4 * X 2 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 := by
    have ha : (C 4 * X 0 ^ 4 * X 2 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
      ((((isHomogeneous_X ℂ 0).pow 4).C_mul _).mul (isHomogeneous_X ℂ 2))
    simpa [neg_mul] using ha.neg
  have h2 : (C (3 - 3 * Complex.I) * X 0 ^ 3 * X 2 ^ 2 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    ((((isHomogeneous_X ℂ 0).pow 3).C_mul _).mul ((isHomogeneous_X ℂ 2).pow 2))
  have h3 : (C (6 + 6 * Complex.I) * X 0 * X 1 ^ 4 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    (((isHomogeneous_X ℂ 0).C_mul _).mul ((isHomogeneous_X ℂ 1).pow 4))
  have h4 : (C 18 * X 0 * X 1 ^ 3 * X 3 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    ((((isHomogeneous_X ℂ 0).C_mul _).mul ((isHomogeneous_X ℂ 1).pow 3)).mul (isHomogeneous_X ℂ 3))
  have h5 : (C (6 - 6 * Complex.I) * X 0 * X 1 ^ 2 * X 3 ^ 2 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    ((((isHomogeneous_X ℂ 0).C_mul _).mul ((isHomogeneous_X ℂ 1).pow 2)).mul ((isHomogeneous_X ℂ 3).pow 2))
  have h6 : (C 4 * X 1 ^ 4 * X 2 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    ((((isHomogeneous_X ℂ 1).pow 4).C_mul _).mul (isHomogeneous_X ℂ 2))
  have h7 : (C (3 - 3 * Complex.I) * X 1 ^ 3 * X 2 * X 3 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    (((((isHomogeneous_X ℂ 1).pow 3).C_mul _).mul (isHomogeneous_X ℂ 2)).mul (isHomogeneous_X ℂ 3))
  exact (((((h1.add h2).sub h3).add h4).sub h5).add h6).sub h7

private lemma isHomogeneous_polyQL2_3 : polyQL2_3.IsHomogeneous 5 := by
  unfold polyQL2_3
  have h1 : (C (6 + 6 * Complex.I) * X 0 ^ 4 * X 1 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    ((((isHomogeneous_X ℂ 0).pow 4).C_mul _).mul (isHomogeneous_X ℂ 1))
  have h2 : (C 4 * X 0 ^ 4 * X 3 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    ((((isHomogeneous_X ℂ 0).pow 4).C_mul _).mul (isHomogeneous_X ℂ 3))
  have h3 : (C 18 * X 0 ^ 3 * X 1 * X 2 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    (((((isHomogeneous_X ℂ 0).pow 3).C_mul _).mul (isHomogeneous_X ℂ 1)).mul (isHomogeneous_X ℂ 2))
  have h4 : (C (3 - 3 * Complex.I) * X 0 ^ 3 * X 2 * X 3 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    (((((isHomogeneous_X ℂ 0).pow 3).C_mul _).mul (isHomogeneous_X ℂ 2)).mul (isHomogeneous_X ℂ 3))
  have h5 : (C (6 - 6 * Complex.I) * X 0 ^ 2 * X 1 * X 2 ^ 2 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    (((((isHomogeneous_X ℂ 0).pow 2).C_mul _).mul (isHomogeneous_X ℂ 1)).mul ((isHomogeneous_X ℂ 2).pow 2))
  have h6 : (C 4 * X 1 ^ 4 * X 3 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    ((((isHomogeneous_X ℂ 1).pow 4).C_mul _).mul (isHomogeneous_X ℂ 3))
  have h7 : (C (3 - 3 * Complex.I) * X 1 ^ 3 * X 3 ^ 2 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 :=
    ((((isHomogeneous_X ℂ 1).pow 3).C_mul _).mul ((isHomogeneous_X ℂ 3).pow 2))
  exact (((((h1.sub h2).sub h3).add h4).add h5).add h6).sub h7

private lemma isHomogeneous_chartUV (k j : Fin 4) : (chartUV k j).IsHomogeneous (chartDeg k) := by
  fin_cases k <;> fin_cases j <;> simp [chartUV, chartDeg]
  · exact isHomogeneous_polyCtilde.mul (isHomogeneous_X ℂ 1)
  · exact isHomogeneous_polyCtilde.mul (isHomogeneous_X ℂ 0)
  · exact isHomogeneous_polyAtilde.mul (isHomogeneous_X ℂ 3)
  · exact isHomogeneous_polyAtilde.mul (isHomogeneous_X ℂ 2)
  · exact isHomogeneous_polyC.mul (isHomogeneous_X ℂ 1)
  · exact isHomogeneous_polyC.mul (isHomogeneous_X ℂ 0)
  · exact isHomogeneous_polyA.mul (isHomogeneous_X ℂ 3)
  · exact isHomogeneous_polyA.mul (isHomogeneous_X ℂ 2)
  · exact isHomogeneous_polyQL1_1
  · exact isHomogeneous_polyQL1_0
  · exact (isHomogeneous_X ℂ 3).mul isHomogeneous_polyR1
  · exact (isHomogeneous_X ℂ 2).mul isHomogeneous_polyR1
  · exact (isHomogeneous_X ℂ 1).mul isHomogeneous_polyR2
  · exact (isHomogeneous_X ℂ 0).mul isHomogeneous_polyR2
  · exact isHomogeneous_polyQL2_3
  · exact isHomogeneous_polyQL2_2

private lemma isHomogeneous_chart (k i : Fin 4) : (chart k i).IsHomogeneous (chartDeg k) := by
  unfold chart
  refine IsHomogeneous.sum _ _ _ (fun j _ => ?_)
  exact (isHomogeneous_aeval_deg_one isHomogeneous_linU (isHomogeneous_chartUV k j)).C_mul _

/-! Part 2: Explicit evaluation in `(u₀, u₁, v₀, v₁)` coordinates -/

private def fA (u0 u1 v0 v1 : ℂ) : ℂ := (1 + Complex.I) * (u0 ^ 3 * v0 + u1 ^ 3 * v1)
private def fB (u0 u1 v0 v1 : ℂ) : ℂ := -3 * (u0 ^ 2 * v0 ^ 2 + u1 ^ 2 * v1 ^ 2)
private def fC (u0 u1 v0 v1 : ℂ) : ℂ := (1 - Complex.I) * (u0 * v0 ^ 3 + u1 * v1 ^ 3)
private def fF (u0 u1 v0 v1 : ℂ) : ℂ := fA u0 u1 v0 v1 + fB u0 u1 v0 v1 + fC u0 u1 v0 v1

private def fCtilde (u0 u1 v0 v1 : ℂ) : ℂ :=
  3 * v0 * v1 - (1 + Complex.I) * (u0 * v1 + u1 * v0)

private def fAtilde (u0 u1 v0 v1 : ℂ) : ℂ :=
  (1 + Complex.I) * (u0 * v1 + u1 * v0) - (3 * Complex.I) * u0 * u1

private def fR1 (u0 u1 v0 v1 : ℂ) : ℂ :=
  4 * (v0 ^ 4 - v1 ^ 4)
  - (9 + 9 * Complex.I) * (u0 * v0 ^ 3 - u1 * v1 ^ 3)
  + (9 * Complex.I) * (u0 ^ 2 * v0 ^ 2 - u1 ^ 2 * v1 ^ 2)

private def fQL1_0 (u0 u1 v0 v1 : ℂ) : ℂ :=
  (3 + 3 * Complex.I) * u0 ^ 2 * v0 ^ 3
  - (3 + 3 * Complex.I) * u0 * u1 * v1 ^ 3
  - 4 * u0 * v0 ^ 4
  + 4 * u0 * v1 ^ 4
  - (6 + 6 * Complex.I) * u1 ^ 2 * v0 * v1 ^ 2
  + 18 * u1 * v0 * v1 ^ 3
  - (6 - 6 * Complex.I) * v0 * v1 ^ 4

private def fQL1_1 (u0 u1 v0 v1 : ℂ) : ℂ :=
  (6 + 6 * Complex.I) * u0 ^ 2 * v0 ^ 2 * v1
  + (3 + 3 * Complex.I) * u0 * u1 * v0 ^ 3
  - 18 * u0 * v0 ^ 3 * v1
  - (3 + 3 * Complex.I) * u1 ^ 2 * v1 ^ 3
  - 4 * u1 * v0 ^ 4
  + 4 * u1 * v1 ^ 4
  + (6 - 6 * Complex.I) * v0 ^ 4 * v1

private def fR2 (u0 u1 v0 v1 : ℂ) : ℂ :=
  4 * (u0 ^ 4 - u1 ^ 4)
  - (9 - 9 * Complex.I) * (u0 ^ 3 * v0 - u1 ^ 3 * v1)
  - (9 * Complex.I) * (u0 ^ 2 * v0 ^ 2 - u1 ^ 2 * v1 ^ 2)

private def fQL2_2 (u0 u1 v0 v1 : ℂ) : ℂ :=
  -4 * u0 ^ 4 * v0
  + (3 - 3 * Complex.I) * u0 ^ 3 * v0 ^ 2
  - (6 + 6 * Complex.I) * u0 * u1 ^ 4
  + 18 * u0 * u1 ^ 3 * v1
  - (6 - 6 * Complex.I) * u0 * u1 ^ 2 * v1 ^ 2
  + 4 * u1 ^ 4 * v0
  - (3 - 3 * Complex.I) * u1 ^ 3 * v0 * v1

private def fQL2_3 (u0 u1 v0 v1 : ℂ) : ℂ :=
  (6 + 6 * Complex.I) * u0 ^ 4 * u1
  - 4 * u0 ^ 4 * v1
  - 18 * u0 ^ 3 * u1 * v0
  + (3 - 3 * Complex.I) * u0 ^ 3 * v0 * v1
  + (6 - 6 * Complex.I) * u0 ^ 2 * u1 * v0 ^ 2
  + 4 * u1 ^ 4 * v1
  - (3 - 3 * Complex.I) * u1 ^ 3 * v1 ^ 2

private def swapM (w : Fin 4 → ℂ) : Fin 4 → ℂ := ![w 1, w 0, w 3, w 2]

private lemma swapM_swapM (w : Fin 4 → ℂ) : swapM (swapM w) = w := by
  ext i; fin_cases i <;> rfl

private lemma swapM_eq_zero (w : Fin 4 → ℂ) : swapM w = 0 ↔ w = 0 := by
  constructor
  · intro h
    ext i; fin_cases i
    · simpa [swapM] using congrFun h 1
    · simpa [swapM] using congrFun h 0
    · simpa [swapM] using congrFun h 3
    · simpa [swapM] using congrFun h 2
  · intro h; rw [h]; ext i; fin_cases i <;> rfl

private lemma swapM_ne_zero (w : Fin 4 → ℂ) : swapM w ≠ 0 ↔ w ≠ 0 :=
  (swapM_eq_zero w).not

private lemma swapM_smul (c : ℂ) (w : Fin 4 → ℂ) : swapM (c • w) = c • swapM w := by
  ext i; fin_cases i <;> rfl

private def iotaUV (k : Fin 4) (u : Fin 4 → ℂ) : Fin 4 → ℂ :=
  match k with
  | 0 => ![fCtilde (u 0) (u 1) (u 2) (u 3) * u 0,
           fCtilde (u 0) (u 1) (u 2) (u 3) * u 1,
           fAtilde (u 0) (u 1) (u 2) (u 3) * u 2,
           fAtilde (u 0) (u 1) (u 2) (u 3) * u 3]
  | 1 => ![fC (u 0) (u 1) (u 2) (u 3) * u 0,
           fC (u 0) (u 1) (u 2) (u 3) * u 1,
           fA (u 0) (u 1) (u 2) (u 3) * u 2,
           fA (u 0) (u 1) (u 2) (u 3) * u 3]
  | 2 => ![fQL1_0 (u 0) (u 1) (u 2) (u 3),
           fQL1_1 (u 0) (u 1) (u 2) (u 3),
           u 2 * fR1 (u 0) (u 1) (u 2) (u 3),
           u 3 * fR1 (u 0) (u 1) (u 2) (u 3)]
  | 3 => ![u 0 * fR2 (u 0) (u 1) (u 2) (u 3),
           u 1 * fR2 (u 0) (u 1) (u 2) (u 3),
           fQL2_2 (u 0) (u 1) (u 2) (u 3),
           fQL2_3 (u 0) (u 1) (u 2) (u 3)]

private def tauUV (k : Fin 4) (u : Fin 4 → ℂ) : Fin 4 → ℂ := swapM (iotaUV k u)

private lemma eval_chartUV_eq (k : Fin 4) (u : Fin 4 → ℂ) :
    (fun j => eval u (chartUV k j)) = tauUV k u := by
  fin_cases k <;> ext j <;> fin_cases j <;>
    simp [chartUV, tauUV, swapM, iotaUV,
      polyA, polyC, polyCtilde, polyAtilde, polyR1, polyR2,
      polyQL1_0, polyQL1_1, polyQL2_2, polyQL2_3,
      fA, fC, fCtilde, fAtilde, fR1, fR2, fQL1_0, fQL1_1, fQL2_2, fQL2_3]

private lemma eval_aeval_linU (v : Fin 4 → ℂ) (p : MvPolynomial (Fin 4) ℂ) :
    eval v (aeval linU p) = eval (Tmat.mulVec v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp [linU, Matrix.mulVec, dotProduct]

private lemma evalChart_eq (k : Fin 4) (v : Fin 4 → ℂ) :
    evalChart k v = TinvMat.mulVec (tauUV k (Tmat.mulVec v)) := by
  ext i
  simp only [evalChart, chart, map_sum, map_mul, eval_C, eval_aeval_linU,
    Matrix.mulVec, dotProduct]
  have h := congrFun (eval_chartUV_eq k (Tmat.mulVec v))
  simp only [h]

private lemma fF_Tmat (v : Fin 4 → ℂ) :
    fF (Tmat.mulVec v 0) (Tmat.mulVec v 1) (Tmat.mulVec v 2) (Tmat.mulVec v 3) =
    -(∑ i : Fin 4, v i ^ 4) := by
  simp [fF, fA, fB, fC, Matrix.mulVec, dotProduct, Tmat, Fin.sum_univ_four]
  ring_nf
  simp only [e8_four, e8_three, e8_sq]
  ring_nf
  simp only [hI5, hI4, hI3, hI2]
  ring

private lemma fermat_iff_fF (v : Fin 4 → ℂ) :
    (∑ i : Fin 4, v i ^ 4 = 0) ↔
    fF (Tmat.mulVec v 0) (Tmat.mulVec v 1) (Tmat.mulVec v 2) (Tmat.mulVec v 3) = 0 := by
  rw [fF_Tmat, neg_eq_zero]

private lemma fF_smul (c : ℂ) (u : Fin 4 → ℂ) :
    fF (c * u 0) (c * u 1) (c * u 2) (c * u 3) = c ^ 4 * fF (u 0) (u 1) (u 2) (u 3) := by
  simp only [fF, fA, fB, fC]; ring

private lemma fF_swapM (u : Fin 4 → ℂ) :
    fF (swapM u 0) (swapM u 1) (swapM u 2) (swapM u 3) = fF (u 0) (u 1) (u 2) (u 3) := by
  simp [swapM, fF, fA, fB, fC]; ring

private lemma iotaUV_smul (k : Fin 4) (c : ℂ) (u : Fin 4 → ℂ) :
    iotaUV k (c • u) = c ^ (chartDeg k) • iotaUV k u := by
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [iotaUV, chartDeg, fA, fC, fCtilde, fAtilde, fR1, fR2,
      fQL1_0, fQL1_1, fQL2_2, fQL2_3] <;> ring

private lemma iotaUV_swapM (k : Fin 4) (u : Fin 4 → ℂ) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ iotaUV k (swapM u) = s • swapM (iotaUV k u) := by
  match k with
  | 0 =>
    refine ⟨1, Or.inl rfl, ?_⟩
    have hCt : fCtilde (u 1) (u 0) (u 3) (u 2) = fCtilde (u 0) (u 1) (u 2) (u 3) := by
      simp only [fCtilde]; ring
    have hAt : fAtilde (u 1) (u 0) (u 3) (u 2) = fAtilde (u 0) (u 1) (u 2) (u 3) := by
      simp only [fAtilde]; ring
    ext i; fin_cases i <;> simp [iotaUV, swapM, hCt, hAt]
  | 1 =>
    refine ⟨1, Or.inl rfl, ?_⟩
    have hA : fA (u 1) (u 0) (u 3) (u 2) = fA (u 0) (u 1) (u 2) (u 3) := by
      simp only [fA]; ring
    have hC : fC (u 1) (u 0) (u 3) (u 2) = fC (u 0) (u 1) (u 2) (u 3) := by
      simp only [fC]; ring
    ext i; fin_cases i <;> simp [iotaUV, swapM, hA, hC]
  | 2 =>
    refine ⟨-1, Or.inr rfl, ?_⟩
    ext i; fin_cases i <;> (simp [iotaUV, swapM, fR1, fQL1_0, fQL1_1]; ring)
  | 3 =>
    refine ⟨-1, Or.inr rfl, ?_⟩
    ext i; fin_cases i <;> (simp [iotaUV, swapM, fR2, fQL2_2, fQL2_3]; ring)

/-! Part 3: Base-point-free cover on `fF = 0` -/

private lemma iotaUV_ne_zero_off_L1_L2 (u : Fin 4 → ℂ)
    (hF : fF (u 0) (u 1) (u 2) (u 3) = 0)
    (hu : u 0 ≠ 0 ∨ u 1 ≠ 0) (hv : u 2 ≠ 0 ∨ u 3 ≠ 0) :
    iotaUV 1 u ≠ 0 ∨ iotaUV 0 u ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h0⟩
  have hC : fC (u 0) (u 1) (u 2) (u 3) = 0 := by
    rcases hu with hu0 | hu1
    · have := congrFun h1 0; simp [iotaUV] at this; exact this.resolve_right hu0
    · have := congrFun h1 1; simp [iotaUV] at this; exact this.resolve_right hu1
  have hA : fA (u 0) (u 1) (u 2) (u 3) = 0 := by
    rcases hv with hv0 | hv1
    · have := congrFun h1 2; simp [iotaUV] at this; exact this.resolve_right hv0
    · have := congrFun h1 3; simp [iotaUV] at this; exact this.resolve_right hv1
  have hB : fB (u 0) (u 1) (u 2) (u 3) = 0 := by
    unfold fF at hF; rw [hA, hC] at hF; linear_combination hF
  have hCt : fCtilde (u 0) (u 1) (u 2) (u 3) = 0 := by
    rcases hu with hu0 | hu1
    · have := congrFun h0 0; simp [iotaUV] at this; exact this.resolve_right hu0
    · have := congrFun h0 1; simp [iotaUV] at this; exact this.resolve_right hu1
  have hAt : fAtilde (u 0) (u 1) (u 2) (u 3) = 0 := by
    rcases hv with hv0 | hv1
    · have := congrFun h0 2; simp [iotaUV] at this; exact this.resolve_right hv0
    · have := congrFun h0 3; simp [iotaUV] at this; exact this.resolve_right hv1
  have h1pI : (1 + Complex.I : ℂ) ≠ 0 := by
    intro hc
    have := congrArg Complex.re hc; simp at this
  have h1mI : (1 - Complex.I : ℂ) ≠ 0 := by
    intro hc
    have := congrArg Complex.re hc; simp at this
  have hA' : u 0 ^ 3 * u 2 + u 1 ^ 3 * u 3 = 0 := by
    unfold fA at hA; exact (mul_eq_zero.mp hA).resolve_left h1pI
  have hB' : u 0 ^ 2 * u 2 ^ 2 + u 1 ^ 2 * u 3 ^ 2 = 0 := by
    unfold fB at hB; linear_combination (-1 / 3 : ℂ) * hB
  have hC' : u 0 * u 2 ^ 3 + u 1 * u 3 ^ 3 = 0 := by
    unfold fC at hC; exact (mul_eq_zero.mp hC).resolve_left h1mI
  by_cases hu0 : u 0 = 0
  · have hu1 : u 1 ≠ 0 := hu.resolve_left (not_not.mpr hu0)
    rw [hu0] at hA' hCt
    have hv1 : u 3 = 0 := by
      have : u 1 ^ 3 * u 3 = 0 := by linear_combination hA'
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hu1)
    have hv0 : u 2 ≠ 0 := hv.resolve_right (not_not.mpr hv1)
    rw [hv1] at hCt
    have : -(1 + Complex.I) * (u 1 * u 2) = 0 := by unfold fCtilde at hCt; linear_combination hCt
    have hprod : u 1 * u 2 = 0 := by
      have hneg : -(1 + Complex.I) ≠ 0 := neg_ne_zero.mpr h1pI
      exact (mul_eq_zero.mp this).resolve_left hneg
    exact (mul_ne_zero hu1 hv0) hprod
  · by_cases hu1 : u 1 = 0
    · rw [hu1] at hA' hCt
      have hv0 : u 2 = 0 := by
        have : u 0 ^ 3 * u 2 = 0 := by linear_combination hA'
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hu0)
      have hv1 : u 3 ≠ 0 := hv.resolve_left (not_not.mpr hv0)
      rw [hv0] at hCt
      have : -(1 + Complex.I) * (u 0 * u 3) = 0 := by unfold fCtilde at hCt; linear_combination hCt
      have hprod : u 0 * u 3 = 0 := (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr h1pI)
      exact (mul_ne_zero hu0 hv1) hprod
    · by_cases hv0 : u 2 = 0
      · have hv1 : u 3 ≠ 0 := hv.resolve_left (not_not.mpr hv0)
        rw [hv0] at hC'
        have : u 1 * u 3 ^ 3 = 0 := by linear_combination hC'
        exact hu1 ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 3 hv1))
      · by_cases hv1 : u 3 = 0
        · rw [hv1] at hC'
          have : u 0 * u 2 ^ 3 = 0 := by linear_combination hC'
          exact hu0 ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 3 hv0))
        · have hcross : u 0 ^ 2 * u 1 ^ 2 * u 2 * u 3 * (u 0 * u 3 - u 1 * u 2) = 0 := by
            linear_combination (u 1 ^ 2 * u 3 ^ 2) * hA' - (u 1 ^ 3 * u 3) * hB'
          have hcross0 : u 0 * u 3 = u 1 * u 2 := by
            have hfac : u 0 ^ 2 * u 1 ^ 2 * u 2 * u 3 ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu0) (pow_ne_zero 2 hu1)) hv0) hv1
            exact sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left hfac)
          have hCt1 : u 3 * (3 * u 2 - 2 * (1 + Complex.I) * u 0) = 0 := by
            unfold fCtilde at hCt
            linear_combination hCt - (1 + Complex.I) * hcross0
          have hrel1 : 3 * u 2 = 2 * (1 + Complex.I) * u 0 :=
            sub_eq_zero.mp ((mul_eq_zero.mp hCt1).resolve_left hv1)
          have hAt1 : u 1 * (2 * (1 + Complex.I) * u 2 - 3 * Complex.I * u 0) = 0 := by
            unfold fAtilde at hAt
            linear_combination hAt - (1 + Complex.I) * hcross0
          have hrel2 : 2 * (1 + Complex.I) * u 2 = 3 * Complex.I * u 0 :=
            sub_eq_zero.mp ((mul_eq_zero.mp hAt1).resolve_left hu1)
          have hcontra : Complex.I * u 0 = 0 := by
            have h9 : 9 * Complex.I * u 0 = 4 * (1 + Complex.I) ^ 2 * u 0 := by
              linear_combination 3 * hrel2.symm + 2 * (1 + Complex.I) * hrel1
            have h8 : 4 * (1 + Complex.I) ^ 2 = 8 * Complex.I := by
              ring_nf; rw [hI2]; ring
            rw [h8] at h9
            linear_combination h9
          exact (mul_ne_zero Complex.I_ne_zero hu0) hcontra

private lemma iotaUV_2_ne_zero_on_L1 (v0 v1 : ℂ) (hv : v0 ≠ 0 ∨ v1 ≠ 0) :
    iotaUV 2 ![0, 0, v0, v1] ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [iotaUV, fQL1_0, fR1] at h0 h2 h3
  have h6 : (6 - 6 * Complex.I : ℂ) ≠ 0 := by
    intro hc; have := congrArg Complex.re hc; simp at this
  rcases h0 with (h6' | hv0) | hv1
  · exact h6 (by linear_combination h6')
  · have hv1 : v1 ≠ 0 := hv.resolve_left (not_not.mpr hv0)
    rw [hv0] at h3
    simp [hv1] at h3
  · have hv0 : v0 ≠ 0 := hv.resolve_right (not_not.mpr hv1)
    rw [hv1] at h2
    simp [hv0] at h2

private lemma iotaUV_3_ne_zero_on_L2 (u0 u1 : ℂ) (hu : u0 ≠ 0 ∨ u1 ≠ 0) :
    iotaUV 3 ![u0, u1, 0, 0] ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [iotaUV, fQL2_2, fR2] at h0 h1 h2
  have h6 : (6 + 6 * Complex.I : ℂ) ≠ 0 := by
    intro hc; have := congrArg Complex.re hc; simp at this
  rcases h2 with (h6' | hu0) | hu1
  · exact h6 (by linear_combination h6')
  · have hu1 : u1 ≠ 0 := hu.resolve_left (not_not.mpr hu0)
    rw [hu0] at h1
    simp [hu1] at h1
  · have hu0 : u0 ≠ 0 := hu.resolve_right (not_not.mpr hu1)
    rw [hu1] at h0
    simp [hu0] at h0

private lemma vec4_eq_cons (u : Fin 4 → ℂ) : u = ![u 0, u 1, u 2, u 3] := by
  ext i; fin_cases i <;> rfl

private lemma iotaUV_exists_ne_zero (u : Fin 4 → ℂ) (hu_nz : u ≠ 0)
    (hF : fF (u 0) (u 1) (u 2) (u 3) = 0) :
    ∃ k, iotaUV k u ≠ 0 := by
  by_cases hu : u 0 = 0 ∧ u 1 = 0
  · have hv : u 2 ≠ 0 ∨ u 3 ≠ 0 := by
      by_contra h; push Not at h
      apply hu_nz; ext i; fin_cases i <;> simp [hu.1, hu.2, h.1, h.2]
    refine ⟨2, ?_⟩
    have heq : u = ![0, 0, u 2, u 3] := by
      ext i; fin_cases i <;> simp [hu.1, hu.2]
    rw [heq]
    exact iotaUV_2_ne_zero_on_L1 (u 2) (u 3) hv
  · by_cases hv : u 2 = 0 ∧ u 3 = 0
    · have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by tauto
      refine ⟨3, ?_⟩
      have heq : u = ![u 0, u 1, 0, 0] := by
        ext i; fin_cases i <;> simp [hv.1, hv.2]
      rw [heq]
      exact iotaUV_3_ne_zero_on_L2 (u 0) (u 1) hu'
    · have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by tauto
      have hv' : u 2 ≠ 0 ∨ u 3 ≠ 0 := by tauto
      rcases iotaUV_ne_zero_off_L1_L2 u hF hu' hv' with h1 | h0
      · exact ⟨1, h1⟩
      · exact ⟨0, h0⟩

/-! Part 4: Pairwise compatibility of charts on `fF = 0` -/

private lemma prop_of_minors {x y : Fin 4 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : ∀ a b : Fin 4, x a * y b = x b * y a) :
    ∃ c : ℂ, c ≠ 0 ∧ x = c • y := by
  have hy_ex : ∃ a : Fin 4, y a ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  rcases hy_ex with ⟨a, hya⟩
  have hxa : x a ≠ 0 := by
    intro h0
    apply hx; ext b
    have := hm a b; rw [h0, zero_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hya
  refine ⟨x a / y a, div_ne_zero hxa hya, ?_⟩
  ext b
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hya]
  exact (hm a b).symm

private lemma id_01 (u0 u1 v0 v1 : ℂ) :
    fAtilde u0 u1 v0 v1 * fC u0 u1 v0 v1 - fCtilde u0 u1 v0 v1 * fA u0 u1 v0 v1 =
    (1 + Complex.I) * (u0 * v1 + u1 * v0) * fF u0 u1 v0 v1 := by
  simp only [fAtilde, fCtilde, fA, fB, fC, fF]; ring_nf; simp only [hI2]; ring

private lemma id_02_0 (u0 u1 v0 v1 : ℂ) :
    fQL1_0 u0 u1 v0 v1 * fAtilde u0 u1 v0 v1 - fR1 u0 u1 v0 v1 * fCtilde u0 u1 v0 v1 * u0 =
    (9 * Complex.I * u0 * v0 * v1 - (6 + 6 * Complex.I) * v0 ^ 2 * v1) * fF u0 u1 v0 v1 := by
  simp only [fQL1_0, fAtilde, fR1, fCtilde, fA, fB, fC, fF]; ring_nf; simp only [hI2]; ring

private lemma id_02_1 (u0 u1 v0 v1 : ℂ) :
    fQL1_1 u0 u1 v0 v1 * fAtilde u0 u1 v0 v1 - fR1 u0 u1 v0 v1 * fCtilde u0 u1 v0 v1 * u1 =
    (-9 * Complex.I * u1 * v0 * v1 + (6 + 6 * Complex.I) * v0 * v1 ^ 2) * fF u0 u1 v0 v1 := by
  simp only [fQL1_1, fAtilde, fR1, fCtilde, fA, fB, fC, fF]; ring_nf; simp only [hI2]; ring

private lemma id_QL1_u (u0 u1 v0 v1 : ℂ) :
    fQL1_0 u0 u1 v0 v1 * u1 - fQL1_1 u0 u1 v0 v1 * u0 =
    -6 * v0 * v1 * fF u0 u1 v0 v1 := by
  simp only [fQL1_0, fQL1_1, fA, fB, fC, fF]; ring

private lemma id_03_2 (u0 u1 v0 v1 : ℂ) :
    fQL2_2 u0 u1 v0 v1 * fCtilde u0 u1 v0 v1 - fR2 u0 u1 v0 v1 * fAtilde u0 u1 v0 v1 * v0 =
    ((6 + 6 * Complex.I) * u0 ^ 2 * u1 - 9 * u0 * u1 * v0) * fF u0 u1 v0 v1 := by
  simp only [fQL2_2, fCtilde, fR2, fAtilde, fA, fB, fC, fF]; ring_nf; simp only [hI2]; ring

private lemma id_03_3 (u0 u1 v0 v1 : ℂ) :
    fQL2_3 u0 u1 v0 v1 * fCtilde u0 u1 v0 v1 - fR2 u0 u1 v0 v1 * fAtilde u0 u1 v0 v1 * v1 =
    (-(6 + 6 * Complex.I) * u0 * u1 ^ 2 + 9 * u0 * u1 * v1) * fF u0 u1 v0 v1 := by
  simp only [fQL2_3, fCtilde, fR2, fAtilde, fA, fB, fC, fF]; ring_nf; simp only [hI2]; ring

private lemma id_QL2_v (u0 u1 v0 v1 : ℂ) :
    fQL2_2 u0 u1 v0 v1 * v1 - fQL2_3 u0 u1 v0 v1 * v0 =
    -6 * u0 * u1 * fF u0 u1 v0 v1 := by
  simp only [fQL2_2, fQL2_3, fA, fB, fC, fF]; ring

private lemma id_12_0 (u0 u1 v0 v1 : ℂ) :
    fQL1_0 u0 u1 v0 v1 * fA u0 u1 v0 v1 - fR1 u0 u1 v0 v1 * fC u0 u1 v0 v1 * u0 =
    ((3 + 3 * Complex.I) * u0 ^ 2 * v0 ^ 3 - (3 + 3 * Complex.I) * u0 * u1 * v1 ^ 3
      - 4 * u0 * v0 ^ 4 + 4 * u0 * v1 ^ 4 - (6 + 6 * Complex.I) * u1 ^ 2 * v0 * v1 ^ 2) *
    fF u0 u1 v0 v1 := by
  simp only [fQL1_0, fA, fR1, fC, fB, fF]; ring_nf; simp only [hI2]; ring

private lemma id_12_1 (u0 u1 v0 v1 : ℂ) :
    fQL1_1 u0 u1 v0 v1 * fA u0 u1 v0 v1 - fR1 u0 u1 v0 v1 * fC u0 u1 v0 v1 * u1 =
    ((6 + 6 * Complex.I) * u0 ^ 2 * v0 ^ 2 * v1 + (3 + 3 * Complex.I) * u0 * u1 * v0 ^ 3
      - (3 + 3 * Complex.I) * u1 ^ 2 * v1 ^ 3 - 4 * u1 * v0 ^ 4 + 4 * u1 * v1 ^ 4) *
    fF u0 u1 v0 v1 := by
  simp only [fQL1_1, fA, fR1, fC, fB, fF]; ring_nf; simp only [hI2]; ring

private lemma id_13_2 (u0 u1 v0 v1 : ℂ) :
    fQL2_2 u0 u1 v0 v1 * fC u0 u1 v0 v1 - fR2 u0 u1 v0 v1 * fA u0 u1 v0 v1 * v0 =
    (-4 * u0 ^ 4 * v0 + (3 - 3 * Complex.I) * u0 ^ 3 * v0 ^ 2
      - (6 - 6 * Complex.I) * u0 * u1 ^ 2 * v1 ^ 2 + 4 * u1 ^ 4 * v0
      - (3 - 3 * Complex.I) * u1 ^ 3 * v0 * v1) * fF u0 u1 v0 v1 := by
  simp only [fQL2_2, fC, fR2, fA, fB, fF]; ring_nf; simp only [hI2]; ring

private lemma id_13_3 (u0 u1 v0 v1 : ℂ) :
    fQL2_3 u0 u1 v0 v1 * fC u0 u1 v0 v1 - fR2 u0 u1 v0 v1 * fA u0 u1 v0 v1 * v1 =
    (-4 * u0 ^ 4 * v1 + (3 - 3 * Complex.I) * u0 ^ 3 * v0 * v1
      + (6 - 6 * Complex.I) * u0 ^ 2 * u1 * v0 ^ 2 + 4 * u1 ^ 4 * v1
      - (3 - 3 * Complex.I) * u1 ^ 3 * v1 ^ 2) * fF u0 u1 v0 v1 := by
  simp only [fQL2_3, fC, fR2, fA, fB, fF]; ring_nf; simp only [hI2]; ring

private lemma minors_0_1 (u : Fin 4 → ℂ) (hF : fF (u 0) (u 1) (u 2) (u 3) = 0)
    (a b : Fin 4) : iotaUV 0 u a * iotaUV 1 u b = iotaUV 0 u b * iotaUV 1 u a := by
  have h01 := id_01 (u 0) (u 1) (u 2) (u 3); rw [hF, mul_zero] at h01
  fin_cases a <;> fin_cases b <;> simp [iotaUV]
  · ring
  · linear_combination -(u 0 * u 2) * h01
  · linear_combination -(u 0 * u 3) * h01
  · ring
  · linear_combination -(u 1 * u 2) * h01
  · linear_combination -(u 1 * u 3) * h01
  · linear_combination (u 0 * u 2) * h01
  · linear_combination (u 1 * u 2) * h01
  · ring
  · linear_combination (u 0 * u 3) * h01
  · linear_combination (u 1 * u 3) * h01
  · ring

private lemma minors_0_2 (u : Fin 4 → ℂ) (hF : fF (u 0) (u 1) (u 2) (u 3) = 0)
    (a b : Fin 4) : iotaUV 0 u a * iotaUV 2 u b = iotaUV 0 u b * iotaUV 2 u a := by
  have h0 := id_02_0 (u 0) (u 1) (u 2) (u 3); rw [hF, mul_zero] at h0
  have h1 := id_02_1 (u 0) (u 1) (u 2) (u 3); rw [hF, mul_zero] at h1
  have hu := id_QL1_u (u 0) (u 1) (u 2) (u 3); rw [hF, mul_zero] at hu
  fin_cases a <;> fin_cases b <;> simp [iotaUV]
  · linear_combination -(fCtilde (u 0) (u 1) (u 2) (u 3)) * hu
  · linear_combination -(u 2) * h0
  · linear_combination -(u 3) * h0
  · linear_combination (fCtilde (u 0) (u 1) (u 2) (u 3)) * hu
  · linear_combination -(u 2) * h1
  · linear_combination -(u 3) * h1
  · linear_combination (u 2) * h0
  · linear_combination (u 2) * h1
  · ring
  · linear_combination (u 3) * h0
  · linear_combination (u 3) * h1
  · ring

private lemma minors_0_3 (u : Fin 4 → ℂ) (hF : fF (u 0) (u 1) (u 2) (u 3) = 0)
    (a b : Fin 4) : iotaUV 0 u a * iotaUV 3 u b = iotaUV 0 u b * iotaUV 3 u a := by
  have h2 := id_03_2 (u 0) (u 1) (u 2) (u 3); rw [hF, mul_zero] at h2
  have h3 := id_03_3 (u 0) (u 1) (u 2) (u 3); rw [hF, mul_zero] at h3
  have hv := id_QL2_v (u 0) (u 1) (u 2) (u 3); rw [hF, mul_zero] at hv
  fin_cases a <;> fin_cases b <;> simp [iotaUV]
  · ring
  · linear_combination (u 0) * h2
  · linear_combination (u 0) * h3
  · ring
  · linear_combination (u 1) * h2
  · linear_combination (u 1) * h3
  · linear_combination -(u 0) * h2
  · linear_combination -(u 1) * h2
  · linear_combination -(fAtilde (u 0) (u 1) (u 2) (u 3)) * hv
  · linear_combination -(u 0) * h3
  · linear_combination -(u 1) * h3
  · linear_combination (fAtilde (u 0) (u 1) (u 2) (u 3)) * hv

private lemma minors_1_2 (u : Fin 4 → ℂ) (hF : fF (u 0) (u 1) (u 2) (u 3) = 0)
    (a b : Fin 4) : iotaUV 1 u a * iotaUV 2 u b = iotaUV 1 u b * iotaUV 2 u a := by
  have h0 := id_12_0 (u 0) (u 1) (u 2) (u 3); rw [hF, mul_zero] at h0
  have h1 := id_12_1 (u 0) (u 1) (u 2) (u 3); rw [hF, mul_zero] at h1
  have hu := id_QL1_u (u 0) (u 1) (u 2) (u 3); rw [hF, mul_zero] at hu
  fin_cases a <;> fin_cases b <;> simp [iotaUV]
  · linear_combination -(fC (u 0) (u 1) (u 2) (u 3)) * hu
  · linear_combination -(u 2) * h0
  · linear_combination -(u 3) * h0
  · linear_combination (fC (u 0) (u 1) (u 2) (u 3)) * hu
  · linear_combination -(u 2) * h1
  · linear_combination -(u 3) * h1
  · linear_combination (u 2) * h0
  · linear_combination (u 2) * h1
  · ring
  · linear_combination (u 3) * h0
  · linear_combination (u 3) * h1
  · ring

private lemma minors_1_3 (u : Fin 4 → ℂ) (hF : fF (u 0) (u 1) (u 2) (u 3) = 0)
    (a b : Fin 4) : iotaUV 1 u a * iotaUV 3 u b = iotaUV 1 u b * iotaUV 3 u a := by
  have h2 := id_13_2 (u 0) (u 1) (u 2) (u 3); rw [hF, mul_zero] at h2
  have h3 := id_13_3 (u 0) (u 1) (u 2) (u 3); rw [hF, mul_zero] at h3
  have hv := id_QL2_v (u 0) (u 1) (u 2) (u 3); rw [hF, mul_zero] at hv
  fin_cases a <;> fin_cases b <;> simp [iotaUV]
  · ring
  · linear_combination (u 0) * h2
  · linear_combination (u 0) * h3
  · ring
  · linear_combination (u 1) * h2
  · linear_combination (u 1) * h3
  · linear_combination -(u 0) * h2
  · linear_combination -(u 1) * h2
  · linear_combination -(fA (u 0) (u 1) (u 2) (u 3)) * hv
  · linear_combination -(u 0) * h3
  · linear_combination -(u 1) * h3
  · linear_combination (fA (u 0) (u 1) (u 2) (u 3)) * hv

private lemma prop_to_0 (u : Fin 4 → ℂ) (hF : fF (u 0) (u 1) (u 2) (u 3) = 0)
    (h0 : iotaUV 0 u ≠ 0) (j : Fin 4) (hj : iotaUV j u ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ iotaUV j u = c • iotaUV 0 u := by
  match j with
  | 0 => exact ⟨1, one_ne_zero, by simp⟩
  | 1 => exact prop_of_minors hj h0 (fun a b => by linear_combination minors_0_1 u hF b a)
  | 2 => exact prop_of_minors hj h0 (fun a b => by linear_combination minors_0_2 u hF b a)
  | 3 => exact prop_of_minors hj h0 (fun a b => by linear_combination minors_0_3 u hF b a)

private lemma prop_to_1 (u : Fin 4 → ℂ) (hF : fF (u 0) (u 1) (u 2) (u 3) = 0)
    (h1 : iotaUV 1 u ≠ 0) (j : Fin 4) (hj : iotaUV j u ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ iotaUV j u = c • iotaUV 1 u := by
  match j with
  | 0 => exact prop_of_minors hj h1 (minors_0_1 u hF)
  | 1 => exact ⟨1, one_ne_zero, by simp⟩
  | 2 => exact prop_of_minors hj h1 (fun a b => by linear_combination minors_1_2 u hF b a)
  | 3 => exact prop_of_minors hj h1 (fun a b => by linear_combination minors_1_3 u hF b a)

private lemma iotaUV_compat (u : Fin 4 → ℂ) (hF : fF (u 0) (u 1) (u 2) (u 3) = 0)
    (j k : Fin 4) (hj : iotaUV j u ≠ 0) (hk : iotaUV k u ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ iotaUV j u = c • iotaUV k u := by
  by_cases hu : u 0 = 0 ∧ u 1 = 0
  · have h_only2 : ∀ m : Fin 4, iotaUV m u ≠ 0 → m = 2 := by
      intro m hm
      fin_cases m
      · exfalso; apply hm; ext i; fin_cases i <;> simp [iotaUV, fAtilde, hu.1, hu.2]
      · exfalso; apply hm; ext i; fin_cases i <;> simp [iotaUV, fA, hu.1, hu.2]
      · rfl
      · exfalso; apply hm; ext i; fin_cases i <;> simp [iotaUV, fR2, fQL2_2, fQL2_3, hu.1, hu.2]
    rw [h_only2 j hj, h_only2 k hk]
    exact ⟨1, one_ne_zero, by simp⟩
  · by_cases hv : u 2 = 0 ∧ u 3 = 0
    · have h_only3 : ∀ m : Fin 4, iotaUV m u ≠ 0 → m = 3 := by
        intro m hm
        fin_cases m
        · exfalso; apply hm; ext i; fin_cases i <;> simp [iotaUV, fCtilde, hv.1, hv.2]
        · exfalso; apply hm; ext i; fin_cases i <;> simp [iotaUV, fC, hv.1, hv.2]
        · exfalso; apply hm; ext i; fin_cases i <;> simp [iotaUV, fR1, fQL1_0, fQL1_1, hv.1, hv.2]
        · rfl
      rw [h_only3 j hj, h_only3 k hk]
      exact ⟨1, one_ne_zero, by simp⟩
    · have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by tauto
      have hv' : u 2 ≠ 0 ∨ u 3 ≠ 0 := by tauto
      rcases iotaUV_ne_zero_off_L1_L2 u hF hu' hv' with h1 | h0
      · rcases prop_to_1 u hF h1 j hj with ⟨cj, hcj, hjeq⟩
        rcases prop_to_1 u hF h1 k hk with ⟨ck, hck, hkeq⟩
        refine ⟨cj / ck, div_ne_zero hcj hck, ?_⟩
        rw [hjeq, hkeq, smul_smul, div_mul_cancel₀ cj hck]
      · rcases prop_to_0 u hF h0 j hj with ⟨cj, hcj, hjeq⟩
        rcases prop_to_0 u hF h0 k hk with ⟨ck, hck, hkeq⟩
        refine ⟨cj / ck, div_ne_zero hcj hck, ?_⟩
        rw [hjeq, hkeq, smul_smul, div_mul_cancel₀ cj hck]

/-! Part 5: Preservation of `fF = 0` -/

private lemma fF_iotaUV_1 (u : Fin 4 → ℂ) (hF : fF (u 0) (u 1) (u 2) (u 3) = 0) :
    fF (iotaUV 1 u 0) (iotaUV 1 u 1) (iotaUV 1 u 2) (iotaUV 1 u 3) = 0 := by
  have hid : fF (fC (u 0) (u 1) (u 2) (u 3) * u 0) (fC (u 0) (u 1) (u 2) (u 3) * u 1)
      (fA (u 0) (u 1) (u 2) (u 3) * u 2) (fA (u 0) (u 1) (u 2) (u 3) * u 3) =
      fA (u 0) (u 1) (u 2) (u 3) ^ 2 * fC (u 0) (u 1) (u 2) (u 3) ^ 2 *
      fF (u 0) (u 1) (u 2) (u 3) := by
    simp only [fF, fA, fB, fC]; ring
  simpa [iotaUV, hF] using hid

private lemma fF_iotaUV_0 (u : Fin 4 → ℂ) (hF : fF (u 0) (u 1) (u 2) (u 3) = 0) :
    fF (iotaUV 0 u 0) (iotaUV 0 u 1) (iotaUV 0 u 2) (iotaUV 0 u 3) = 0 := by
  set ct := fCtilde (u 0) (u 1) (u 2) (u 3)
  set at_ := fAtilde (u 0) (u 1) (u 2) (u 3)
  have h1 : fF (ct * u 0) (ct * u 1) (at_ * u 2) (at_ * u 3) =
      ct * at_ * (ct * at_ * fF (u 0) (u 1) (u 2) (u 3) -
        (ct - at_) * (at_ * fC (u 0) (u 1) (u 2) (u 3) - ct * fA (u 0) (u 1) (u 2) (u 3))) := by
    simp only [fF, fA, fB, fC]; ring
  have h01 := id_01 (u 0) (u 1) (u 2) (u 3)
  change fF (ct * u 0) (ct * u 1) (at_ * u 2) (at_ * u 3) = 0
  rw [h1, h01, hF]
  ring

private lemma fF_iotaUV_2_on_L1 (v0 v1 : ℂ) :
    fF (iotaUV 2 ![0, 0, v0, v1] 0) (iotaUV 2 ![0, 0, v0, v1] 1)
       (iotaUV 2 ![0, 0, v0, v1] 2) (iotaUV 2 ![0, 0, v0, v1] 3) = 0 := by
  change fF (fQL1_0 0 0 v0 v1) (fQL1_1 0 0 v0 v1) (v0 * fR1 0 0 v0 v1) (v1 * fR1 0 0 v0 v1) = 0
  simp only [fF, fA, fB, fC, fQL1_0, fQL1_1, fR1]
  ring_nf; simp only [hI4, hI3, hI2]; ring

private lemma fF_iotaUV_3_on_L2 (u0 u1 : ℂ) :
    fF (iotaUV 3 ![u0, u1, 0, 0] 0) (iotaUV 3 ![u0, u1, 0, 0] 1)
       (iotaUV 3 ![u0, u1, 0, 0] 2) (iotaUV 3 ![u0, u1, 0, 0] 3) = 0 := by
  change fF (u0 * fR2 u0 u1 0 0) (u1 * fR2 u0 u1 0 0) (fQL2_2 u0 u1 0 0) (fQL2_3 u0 u1 0 0) = 0
  simp only [fF, fA, fB, fC, fQL2_2, fQL2_3, fR2]
  ring_nf; simp only [hI4, hI3, hI2]; ring

private lemma fF_iotaUV (k : Fin 4) (u : Fin 4 → ℂ) (hF : fF (u 0) (u 1) (u 2) (u 3) = 0) :
    fF (iotaUV k u 0) (iotaUV k u 1) (iotaUV k u 2) (iotaUV k u 3) = 0 := by
  by_cases hkz : iotaUV k u = 0
  · rw [hkz]; simp [fF, fA, fB, fC]
  · by_cases hu : u 0 = 0 ∧ u 1 = 0
    · have heq : u = ![0, 0, u 2, u 3] := by ext i; fin_cases i <;> simp [hu.1, hu.2]
      rw [heq]
      fin_cases k
      · simp [iotaUV, fAtilde, fF, fA, fB, fC]
      · simp [iotaUV, fA, fF, fB, fC]
      · exact fF_iotaUV_2_on_L1 (u 2) (u 3)
      · simp [iotaUV, fR2, fQL2_2, fQL2_3, fF, fA, fB, fC]
    · by_cases hv : u 2 = 0 ∧ u 3 = 0
      · have heq : u = ![u 0, u 1, 0, 0] := by ext i; fin_cases i <;> simp [hv.1, hv.2]
        rw [heq]
        fin_cases k
        · simp [iotaUV, fCtilde, fF, fA, fB, fC]
        · simp [iotaUV, fC, fF, fA, fB]
        · simp [iotaUV, fR1, fQL1_0, fQL1_1, fF, fA, fB, fC]
        · exact fF_iotaUV_3_on_L2 (u 0) (u 1)
      · have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by tauto
        have hv' : u 2 ≠ 0 ∨ u 3 ≠ 0 := by tauto
        rcases iotaUV_ne_zero_off_L1_L2 u hF hu' hv' with h1 | h0
        · rcases iotaUV_compat u hF k 1 hkz h1 with ⟨c, _, hc⟩
          rw [hc]
          simpa [fF_iotaUV_1 u hF] using fF_smul c (iotaUV 1 u)
        · rcases iotaUV_compat u hF k 0 hkz h0 with ⟨c, _, hc⟩
          rw [hc]
          simpa [fF_iotaUV_0 u hF] using fF_smul c (iotaUV 0 u)

/-! Part 6: Involution property `ι(ι([u])) = [u]` -/

private lemma iotaUV_invol_of_one (u : Fin 4 → ℂ) (hF : fF (u 0) (u 1) (u 2) (u 3) = 0)
    (j0 k0 : Fin 4) (hj0 : iotaUV j0 u ≠ 0)
    (h0 : ∃ c0 : ℂ, c0 ≠ 0 ∧ iotaUV k0 (iotaUV j0 u) = c0 • u) :
    ∀ j k : Fin 4, iotaUV j u ≠ 0 → iotaUV k (iotaUV j u) ≠ 0 →
      ∃ c : ℂ, c ≠ 0 ∧ iotaUV k (iotaUV j u) = c • u := by
  intro j k hj hk
  rcases h0 with ⟨c0, hc0, heq0⟩
  rcases iotaUV_compat u hF j j0 hj hj0 with ⟨c1, hc1, hjeq⟩
  have hF_j0 : fF (iotaUV j0 u 0) (iotaUV j0 u 1) (iotaUV j0 u 2) (iotaUV j0 u 3) = 0 :=
    fF_iotaUV j0 u hF
  have hk_j0 : iotaUV k (iotaUV j0 u) ≠ 0 := by
    intro hz
    rw [hjeq, iotaUV_smul, hz, smul_zero] at hk
    exact hk rfl
  have hk0_j0 : iotaUV k0 (iotaUV j0 u) ≠ 0 := by
    intro hz
    rw [hz] at heq0
    have hu0 : u = 0 := (smul_eq_zero.mp heq0.symm).resolve_left hc0
    rw [hu0] at hj
    fin_cases j <;> apply hj <;> ext i <;> fin_cases i <;>
      simp [iotaUV, fA, fC, fAtilde, fCtilde, fR1, fR2, fQL1_0, fQL1_1, fQL2_2, fQL2_3]
  rcases iotaUV_compat (iotaUV j0 u) hF_j0 k k0 hk_j0 hk0_j0 with ⟨c2, hc2, hkeq⟩
  refine ⟨c1 ^ (chartDeg k) * c2 * c0,
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc1) hc2) hc0, ?_⟩
  rw [hjeq, iotaUV_smul, hkeq, heq0, smul_smul, smul_smul]

private lemma iotaUV_invol_L1 (v0 v1 : ℂ) (hv : v0 ≠ 0 ∨ v1 ≠ 0) :
    ∃ k0 : Fin 4, ∃ c0 : ℂ, c0 ≠ 0 ∧
      iotaUV k0 (iotaUV 2 ![0, 0, v0, v1]) = c0 • ![0, 0, v0, v1] := by
  by_cases hv0 : v0 = 0
  · have hv1 : v1 ≠ 0 := hv.resolve_left (not_not.mpr hv0)
    refine ⟨2, 4 ^ 6 * v1 ^ 24, mul_ne_zero (by norm_num) (pow_ne_zero 24 hv1), ?_⟩
    rw [hv0]
    ext i; fin_cases i <;> simp [iotaUV, fQL1_0, fQL1_1, fR1] <;> ring
  · by_cases hv1 : v1 = 0
    · refine ⟨2, 4 ^ 6 * v0 ^ 24, mul_ne_zero (by norm_num) (pow_ne_zero 24 hv0), ?_⟩
      rw [hv1]
      ext i; fin_cases i <;> simp [iotaUV, fQL1_0, fQL1_1, fR1] <;> ring
    · by_cases h4 : v0 ^ 4 - v1 ^ 4 = 0
      · have h4eq : v0 ^ 4 = v1 ^ 4 := sub_eq_zero.mp h4
        refine ⟨3, -373248 * v0 ^ 24, mul_ne_zero (by norm_num) (pow_ne_zero 24 hv0), ?_⟩
        have hq : iotaUV 2 ![0, 0, v0, v1] =
            ![(-6 + 6 * Complex.I) * v0 * v1 ^ 4, (6 - 6 * Complex.I) * v0 ^ 4 * v1, 0, 0] := by
          ext i; fin_cases i <;> simp [iotaUV, fQL1_0, fQL1_1, fR1, h4eq] <;> ring
        rw [hq]
        have h16 : v1 ^ 16 = v0 ^ 16 := by
          calc v1 ^ 16 = (v1 ^ 4) ^ 4 := by ring
            _ = (v0 ^ 4) ^ 4 := by rw [h4eq]
            _ = v0 ^ 16 := by ring
        have h8 : v1 ^ 8 = v0 ^ 8 := by
          calc v1 ^ 8 = (v1 ^ 4) ^ 2 := by ring
            _ = (v0 ^ 4) ^ 2 := by rw [h4eq]
            _ = v0 ^ 8 := by ring
        have h17 : v1 ^ 17 = v0 ^ 16 * v1 := by
          calc v1 ^ 17 = v1 ^ 16 * v1 := by ring
            _ = v0 ^ 16 * v1 := by rw [h16]
        have h4' : v1 ^ 4 = v0 ^ 4 := h4eq.symm
        ext i; fin_cases i <;> simp [iotaUV, fR2, fQL2_2, fQL2_3]
        · right; ring_nf; simp only [hI4, hI3, hI2]; rw [h16, h4']; ring
        · right; ring_nf; simp only [hI4, hI3, hI2]; rw [h16, h4']; ring
        · ring_nf; simp only [hI6, hI5, hI4, hI2]; rw [h8]; ring
        · ring_nf; simp only [hI6, hI5, hI4, hI2]; rw [h17]; ring
      · by_cases h4p : v0 ^ 4 + v1 ^ 4 = 0
        · refine ⟨0, 4 * (v0 ^ 4 - v1 ^ 4) *
            (24 * v0 * v1 * (2 * v0 ^ 4 + v1 ^ 4) * (v0 ^ 4 + 2 * v1 ^ 4)), ?_, ?_⟩
          · have h2p : 2 * v0 ^ 4 + v1 ^ 4 ≠ 0 := by
              intro h; have : v0 ^ 4 = 0 := by linear_combination h - h4p
              exact hv0 (eq_zero_of_pow_eq_zero this)
            have hp2 : v0 ^ 4 + 2 * v1 ^ 4 ≠ 0 := by
              intro h; have : v1 ^ 4 = 0 := by linear_combination h - h4p
              exact hv1 (eq_zero_of_pow_eq_zero this)
            exact mul_ne_zero (mul_ne_zero (by norm_num) h4)
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hv0) hv1) h2p) hp2)
          · set q0 := fQL1_0 0 0 v0 v1
            set q1 := fQL1_1 0 0 v0 v1
            set q2 := v0 * fR1 0 0 v0 v1
            set q3 := v1 * fR1 0 0 v0 v1
            have hCtq : fCtilde q0 q1 q2 q3 = 0 := by
              simp only [q0, q1, q2, q3, fCtilde, fQL1_0, fQL1_1, fR1]; ring_nf; try simp only [hI2]; try ring
            have hAtq : fAtilde q0 q1 q2 q3 =
                24 * v0 * v1 * (2 * v0 ^ 4 + v1 ^ 4) * (v0 ^ 4 + 2 * v1 ^ 4) := by
              simp only [q0, q1, q2, q3, fAtilde, fQL1_0, fQL1_1, fR1]; ring_nf; try simp only [hI3, hI2]; try ring
            have hq2 : q2 = 4 * (v0 ^ 4 - v1 ^ 4) * v0 := by simp only [q2, fR1]; ring
            have hq3 : q3 = 4 * (v0 ^ 4 - v1 ^ 4) * v1 := by simp only [q3, fR1]; ring
            have hq_eq : iotaUV 2 ![0, 0, v0, v1] = ![q0, q1, q2, q3] := rfl
            rw [hq_eq]
            ext i; fin_cases i <;> (simp [iotaUV, hCtq, hAtq]; try simp [hq2, hq3]; try ring)
        · refine ⟨1, 4 * (v0 ^ 4 - v1 ^ 4) *
            (-3456 * Complex.I * v0 ^ 4 * v1 ^ 4 * (v0 ^ 4 - v1 ^ 4) ^ 2 * (v0 ^ 4 + v1 ^ 4)), ?_, ?_⟩
          · exact mul_ne_zero (mul_ne_zero (by norm_num) h4)
              (mul_ne_zero (mul_ne_zero (mul_ne_zero
                (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (pow_ne_zero 4 hv0))
                (pow_ne_zero 4 hv1)) (pow_ne_zero 2 h4)) h4p)
          · set q0 := fQL1_0 0 0 v0 v1
            set q1 := fQL1_1 0 0 v0 v1
            set q2 := v0 * fR1 0 0 v0 v1
            set q3 := v1 * fR1 0 0 v0 v1
            have hCq : fC q0 q1 q2 q3 = 0 := by
              simp only [q0, q1, q2, q3, fC, fQL1_0, fQL1_1, fR1]; ring_nf; try simp only [hI2]; try ring
            have hAq : fA q0 q1 q2 q3 =
                -3456 * Complex.I * v0 ^ 4 * v1 ^ 4 * (v0 ^ 4 - v1 ^ 4) ^ 2 * (v0 ^ 4 + v1 ^ 4) := by
              simp only [q0, q1, q2, q3, fA, fQL1_0, fQL1_1, fR1]; ring_nf; try simp only [hI4, hI3, hI2]; try ring
            have hq2 : q2 = 4 * (v0 ^ 4 - v1 ^ 4) * v0 := by simp only [q2, fR1]; ring
            have hq3 : q3 = 4 * (v0 ^ 4 - v1 ^ 4) * v1 := by simp only [q3, fR1]; ring
            have hq_eq : iotaUV 2 ![0, 0, v0, v1] = ![q0, q1, q2, q3] := rfl
            rw [hq_eq]
            ext i; fin_cases i <;> (simp [iotaUV, hCq, hAq]; try simp [hq2, hq3]; try ring)

private lemma iotaUV_invol_L2 (u0 u1 : ℂ) (hu : u0 ≠ 0 ∨ u1 ≠ 0) :
    ∃ k0 : Fin 4, ∃ c0 : ℂ, c0 ≠ 0 ∧
      iotaUV k0 (iotaUV 3 ![u0, u1, 0, 0]) = c0 • ![u0, u1, 0, 0] := by
  by_cases hu0 : u0 = 0
  · have hu1 : u1 ≠ 0 := hu.resolve_left (not_not.mpr hu0)
    refine ⟨3, 4 ^ 6 * u1 ^ 24, mul_ne_zero (by norm_num) (pow_ne_zero 24 hu1), ?_⟩
    rw [hu0]
    ext i; fin_cases i <;> simp [iotaUV, fQL2_2, fQL2_3, fR2] <;> ring
  · by_cases hu1 : u1 = 0
    · refine ⟨3, 4 ^ 6 * u0 ^ 24, mul_ne_zero (by norm_num) (pow_ne_zero 24 hu0), ?_⟩
      rw [hu1]
      ext i; fin_cases i <;> simp [iotaUV, fQL2_2, fQL2_3, fR2] <;> ring
    · by_cases h4 : u0 ^ 4 - u1 ^ 4 = 0
      · have h4eq : u0 ^ 4 = u1 ^ 4 := sub_eq_zero.mp h4
        refine ⟨2, -373248 * u0 ^ 24, mul_ne_zero (by norm_num) (pow_ne_zero 24 hu0), ?_⟩
        have hq : iotaUV 3 ![u0, u1, 0, 0] =
            ![0, 0, -(6 + 6 * Complex.I) * u0 * u1 ^ 4, (6 + 6 * Complex.I) * u0 ^ 4 * u1] := by
          ext i; fin_cases i <;> simp [iotaUV, fQL2_2, fQL2_3, fR2, h4eq] <;> ring
        rw [hq]
        have h16 : u1 ^ 16 = u0 ^ 16 := by
          calc u1 ^ 16 = (u1 ^ 4) ^ 4 := by ring
            _ = (u0 ^ 4) ^ 4 := by rw [h4eq]
            _ = u0 ^ 16 := by ring
        have h8 : u1 ^ 8 = u0 ^ 8 := by
          calc u1 ^ 8 = (u1 ^ 4) ^ 2 := by ring
            _ = (u0 ^ 4) ^ 2 := by rw [h4eq]
            _ = u0 ^ 8 := by ring
        have h17 : u1 ^ 17 = u0 ^ 16 * u1 := by
          calc u1 ^ 17 = u1 ^ 16 * u1 := by ring
            _ = u0 ^ 16 * u1 := by rw [h16]
        have h4' : u1 ^ 4 = u0 ^ 4 := h4eq.symm
        ext i; fin_cases i <;> simp [iotaUV, fR1, fQL1_0, fQL1_1]
        · ring_nf; simp only [hI6, hI5, hI4, hI2]; rw [h8]; ring
        · ring_nf; simp only [hI6, hI5, hI4, hI2]; rw [h17]; ring
        · right; ring_nf; simp only [hI4, hI3, hI2]; rw [h16, h4']; ring
        · right; ring_nf; simp only [hI4, hI3, hI2]; rw [h16, h4']; ring
      · by_cases h4p : u0 ^ 4 + u1 ^ 4 = 0
        · refine ⟨0, 4 * (u0 ^ 4 - u1 ^ 4) *
            (-24 * Complex.I * u0 * u1 * (2 * u0 ^ 4 + u1 ^ 4) * (u0 ^ 4 + 2 * u1 ^ 4)), ?_, ?_⟩
          · have h2p : 2 * u0 ^ 4 + u1 ^ 4 ≠ 0 := by
              intro h; have : u0 ^ 4 = 0 := by linear_combination h - h4p
              exact hu0 (eq_zero_of_pow_eq_zero this)
            have hp2 : u0 ^ 4 + 2 * u1 ^ 4 ≠ 0 := by
              intro h; have : u1 ^ 4 = 0 := by linear_combination h - h4p
              exact hu1 (eq_zero_of_pow_eq_zero this)
            exact mul_ne_zero (mul_ne_zero (by norm_num) h4)
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
                (mul_ne_zero (by norm_num) Complex.I_ne_zero) hu0) hu1) h2p) hp2)
          · set q0 := u0 * fR2 u0 u1 0 0
            set q1 := u1 * fR2 u0 u1 0 0
            set q2 := fQL2_2 u0 u1 0 0
            set q3 := fQL2_3 u0 u1 0 0
            have hAtq : fAtilde q0 q1 q2 q3 = 0 := by
              simp only [q0, q1, q2, q3, fAtilde, fQL2_2, fQL2_3, fR2]; ring_nf; try simp only [hI2]; try ring
            have hCtq : fCtilde q0 q1 q2 q3 =
                -24 * Complex.I * u0 * u1 * (2 * u0 ^ 4 + u1 ^ 4) * (u0 ^ 4 + 2 * u1 ^ 4) := by
              simp only [q0, q1, q2, q3, fCtilde, fQL2_2, fQL2_3, fR2]; ring_nf; try simp only [hI3, hI2]; try ring
            have hq0 : q0 = 4 * (u0 ^ 4 - u1 ^ 4) * u0 := by simp only [q0, fR2]; ring
            have hq1 : q1 = 4 * (u0 ^ 4 - u1 ^ 4) * u1 := by simp only [q1, fR2]; ring
            have hq_eq : iotaUV 3 ![u0, u1, 0, 0] = ![q0, q1, q2, q3] := rfl
            rw [hq_eq]
            ext i; fin_cases i <;> (simp [iotaUV, hAtq, hCtq]; try simp [hq0, hq1]; try ring)
        · refine ⟨1, 4 * (u0 ^ 4 - u1 ^ 4) *
            (3456 * Complex.I * u0 ^ 4 * u1 ^ 4 * (u0 ^ 4 - u1 ^ 4) ^ 2 * (u0 ^ 4 + u1 ^ 4)), ?_, ?_⟩
          · exact mul_ne_zero (mul_ne_zero (by norm_num) h4)
              (mul_ne_zero (mul_ne_zero (mul_ne_zero
                (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (pow_ne_zero 4 hu0))
                (pow_ne_zero 4 hu1)) (pow_ne_zero 2 h4)) h4p)
          · set q0 := u0 * fR2 u0 u1 0 0
            set q1 := u1 * fR2 u0 u1 0 0
            set q2 := fQL2_2 u0 u1 0 0
            set q3 := fQL2_3 u0 u1 0 0
            have hAq : fA q0 q1 q2 q3 = 0 := by
              simp only [q0, q1, q2, q3, fA, fQL2_2, fQL2_3, fR2]; ring_nf; try simp only [hI2]; try ring
            have hCq : fC q0 q1 q2 q3 =
                3456 * Complex.I * u0 ^ 4 * u1 ^ 4 * (u0 ^ 4 - u1 ^ 4) ^ 2 * (u0 ^ 4 + u1 ^ 4) := by
              simp only [q0, q1, q2, q3, fC, fQL2_2, fQL2_3, fR2]; ring_nf; try simp only [hI4, hI3, hI2]; try ring
            have hq0 : q0 = 4 * (u0 ^ 4 - u1 ^ 4) * u0 := by simp only [q0, fR2]; ring
            have hq1 : q1 = 4 * (u0 ^ 4 - u1 ^ 4) * u1 := by simp only [q1, fR2]; ring
            have hq_eq : iotaUV 3 ![u0, u1, 0, 0] = ![q0, q1, q2, q3] := rfl
            rw [hq_eq]
            ext i; fin_cases i <;> (simp [iotaUV, hAq, hCq]; try simp [hq0, hq1]; try ring)

private lemma iotaUV_invol_Er (u0 v0 r : ℂ) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0) (hr4 : r ^ 4 = -1) :
    ∃ k0 : Fin 4, ∃ c0 : ℂ, c0 ≠ 0 ∧
      iotaUV k0 (iotaUV 0 ![u0, r * u0, v0, r * v0]) = c0 • ![u0, r * u0, v0, r * v0] := by
  have hr_nz : r ≠ 0 := by intro h; rw [h] at hr4; norm_num at hr4
  by_cases hct : 3 * v0 - 2 * (1 + Complex.I) * u0 = 0
  · have hu0_v : u0 = (3 * (1 - Complex.I) / 4) * v0 := by
      have : 4 * u0 = 3 * (1 - Complex.I) * v0 := by
        have hmul : (1 - Complex.I) * (3 * v0 - 2 * (1 + Complex.I) * u0) = 0 := by rw [hct, mul_zero]
        have h2 : (1 - Complex.I) * (1 + Complex.I) = 2 := by ring_nf; rw [hI2]; ring
        linear_combination -hmul - (2 * u0) * h2
      linear_combination (1 / 4 : ℂ) * this
    have hCt0 : fCtilde u0 (r * u0) v0 (r * v0) = 0 := by
      simp only [fCtilde]; rw [hu0_v]; ring_nf; simp only [hI2]; ring
    have hAt0 : fAtilde u0 (r * u0) v0 (r * v0) = -3 * r * v0 ^ 2 / 8 := by
      simp only [fAtilde]; rw [hu0_v]; ring_nf; simp only [hI3, hI2]; ring
    have hq0 : iotaUV 0 ![u0, r * u0, v0, r * v0] =
        ![0, 0, -3 * r * v0 ^ 3 / 8, -3 * r ^ 2 * v0 ^ 3 / 8] := by
      ext i; fin_cases i <;> simp [iotaUV, hCt0, hAt0] <;> ring
    have hs_nz : -3 * r * v0 ^ 3 / 8 ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr_nz) (pow_ne_zero 3 hv0)) (by norm_num)
    refine ⟨2, 8 * (-3 * r * v0 ^ 3 / 8) ^ 5 / v0,
      div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 hs_nz)) hv0, ?_⟩
    rw [hq0]
    have hfac_eq : ∀ s : ℂ, iotaUV 2 ![0, 0, s, r * s] =
        (8 * s ^ 5 / v0) • ![u0, r * u0, v0, r * v0] := by
      intro s
      ext i; fin_cases i <;> simp [iotaUV, fQL1_0, fQL1_1, fR1] <;>
        ((try rw [hu0_v]); field_simp [hv0]; ring_nf; try simp only [hr4]; try ring)
    have hr_s : -3 * r ^ 2 * v0 ^ 3 / 8 = r * (-3 * r * v0 ^ 3 / 8) := by ring
    rw [hr_s]
    exact hfac_eq _
  · by_cases hat : 2 * (1 + Complex.I) * v0 - 3 * Complex.I * u0 = 0
    · have hv0_u : v0 = (3 * (1 + Complex.I) / 4) * u0 := by
        have hmul : (1 - Complex.I) * (2 * (1 + Complex.I) * v0 - 3 * Complex.I * u0) = 0 := by rw [hat, mul_zero]
        have h2 : (1 - Complex.I) * (1 + Complex.I) = 2 := by ring_nf; rw [hI2]; ring
        have h4u : 4 * v0 = 3 * (1 + Complex.I) * u0 := by
          linear_combination hmul - (2 * v0) * h2 - (3 * u0) * hI2
        linear_combination (1 / 4 : ℂ) * h4u
      have hAt0 : fAtilde u0 (r * u0) v0 (r * v0) = 0 := by
        simp only [fAtilde]; rw [hv0_u]; ring_nf; simp only [hI2]; ring
      have hCt0 : fCtilde u0 (r * u0) v0 (r * v0) = 3 * Complex.I * r * u0 ^ 2 / 8 := by
        simp only [fCtilde]; rw [hv0_u]; ring_nf; simp only [hI2]; ring
      have hq0 : iotaUV 0 ![u0, r * u0, v0, r * v0] =
          ![3 * Complex.I * r * u0 ^ 3 / 8, 3 * Complex.I * r ^ 2 * u0 ^ 3 / 8, 0, 0] := by
        ext i; fin_cases i <;> simp [iotaUV, hCt0, hAt0] <;> ring
      have hs_nz : 3 * Complex.I * r * u0 ^ 3 / 8 ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hr_nz) (pow_ne_zero 3 hu0)) (by norm_num)
      refine ⟨3, 8 * (3 * Complex.I * r * u0 ^ 3 / 8) ^ 5 / u0,
        div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 hs_nz)) hu0, ?_⟩
      rw [hq0]
      have hfac_eq : ∀ s : ℂ, iotaUV 3 ![s, r * s, 0, 0] =
          (8 * s ^ 5 / u0) • ![u0, r * u0, v0, r * v0] := by
        intro s
        ext i; fin_cases i <;> simp [iotaUV, fQL2_2, fQL2_3, fR2] <;>
          ((try rw [hv0_u]); field_simp [hu0]; ring_nf; try simp only [hr4]; try ring)
      have hr_s : 3 * Complex.I * r ^ 2 * u0 ^ 3 / 8 = r * (3 * Complex.I * r * u0 ^ 3 / 8) := by ring
      rw [hr_s]
      exact hfac_eq _
    · refine ⟨0, -Complex.I * r ^ 4 * u0 ^ 3 * v0 ^ 3 *
        (3 * v0 - 2 * (1 + Complex.I) * u0) * (2 * (1 + Complex.I) * v0 - 3 * Complex.I * u0), ?_, ?_⟩
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (neg_ne_zero.mpr Complex.I_ne_zero) (pow_ne_zero 4 hr_nz))
          (pow_ne_zero 3 hu0)) (pow_ne_zero 3 hv0)) hct) hat
      · ext i; fin_cases i <;> simp [iotaUV, fCtilde, fAtilde] <;>
          (ring_nf; simp only [hI4, hI3, hI2]; ring)

private lemma iotaUV_invol_A0 (u : Fin 4 → ℂ) (hF : fF (u 0) (u 1) (u 2) (u 3) = 0)
    (hu' : u 0 ≠ 0 ∨ u 1 ≠ 0) (hA : fA (u 0) (u 1) (u 2) (u 3) = 0)
    (hC : fC (u 0) (u 1) (u 2) (u 3) ≠ 0) :
    iotaUV 1 u ≠ 0 ∧ ∃ c0 : ℂ, c0 ≠ 0 ∧ iotaUV 3 (iotaUV 1 u) = c0 • u := by
  have h1_nz : iotaUV 1 u ≠ 0 := by
    intro h
    rcases hu' with hu0 | hu1
    · have := congrFun h 0; simp [iotaUV] at this; exact hC (this.resolve_right hu0)
    · have := congrFun h 1; simp [iotaUV] at this; exact hC (this.resolve_right hu1)
  refine ⟨h1_nz, ?_⟩
  have hB_C : fB (u 0) (u 1) (u 2) (u 3) + fC (u 0) (u 1) (u 2) (u 3) = 0 := by
    unfold fF at hF; rw [hA] at hF; linear_combination hF
  have h1pI : (1 + Complex.I : ℂ) ≠ 0 := by
    intro hc; have := congrArg Complex.re hc; simp at this
  have hA' : u 0 ^ 3 * u 2 + u 1 ^ 3 * u 3 = 0 := by
    unfold fA at hA; exact (mul_eq_zero.mp hA).resolve_left h1pI
  have hu0 : u 0 ≠ 0 := by
    intro h; rw [h] at hA'
    have hu1 : u 1 ≠ 0 := hu'.resolve_left (not_not.mpr h)
    have hv1 : u 3 = 0 := (mul_eq_zero.mp (by linear_combination hA')).resolve_left (pow_ne_zero 3 hu1)
    apply hC; simp [fC, h, hv1]
  have hu1 : u 1 ≠ 0 := by
    intro h; rw [h] at hA'
    have hv0 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hA')).resolve_left (pow_ne_zero 3 hu0)
    apply hC; simp [fC, h, hv0]
  set t := u 3 / u 0 ^ 3
  have hv1_t : u 3 = t * u 0 ^ 3 := by simp [t, div_mul_cancel₀ _ (pow_ne_zero 3 hu0)]
  have hv0_t : u 2 = -t * u 1 ^ 3 := by
    rw [hv1_t] at hA'
    have : u 0 ^ 3 * (u 2 + t * u 1 ^ 3) = 0 := by linear_combination hA'
    have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hu0)
    linear_combination this
  have ht_nz : t ≠ 0 := by
    intro ht; rw [ht] at hv0_t hv1_t; simp at hv0_t hv1_t; exact hC (by simp [fC, hv0_t, hv1_t])
  have hC_fac : fC (u 0) (u 1) (u 2) (u 3) =
      (1 - Complex.I) * t ^ 3 * u 0 * u 1 * (u 0 ^ 4 - u 1 ^ 4) * (u 0 ^ 4 + u 1 ^ 4) := by
    rw [hv0_t, hv1_t]; simp [fC]; ring
  have hu4_m : u 0 ^ 4 - u 1 ^ 4 ≠ 0 := by
    intro h; rw [h, mul_zero, zero_mul] at hC_fac; exact hC hC_fac
  have hu4_p : u 0 ^ 4 + u 1 ^ 4 ≠ 0 := by
    intro h; rw [h, mul_zero] at hC_fac; exact hC hC_fac
  have hrel_t : (1 - Complex.I) * t * (u 0 ^ 4 - u 1 ^ 4) = 3 * u 0 * u 1 := by
    have hBC_fac : t ^ 2 * u 0 * u 1 * (u 0 ^ 4 + u 1 ^ 4) *
        ((1 - Complex.I) * t * (u 0 ^ 4 - u 1 ^ 4) - 3 * u 0 * u 1) = 0 := by
      have : fB (u 0) (u 1) (u 2) (u 3) + fC (u 0) (u 1) (u 2) (u 3) =
          t ^ 2 * u 0 * u 1 * (u 0 ^ 4 + u 1 ^ 4) *
          ((1 - Complex.I) * t * (u 0 ^ 4 - u 1 ^ 4) - 3 * u 0 * u 1) := by
        rw [hv0_t, hv1_t]; simp [fB, fC]; ring
      rw [← this]; exact hB_C
    have hpre : t ^ 2 * u 0 * u 1 * (u 0 ^ 4 + u 1 ^ 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht_nz) hu0) hu1) hu4_p
    exact sub_eq_zero.mp ((mul_eq_zero.mp hBC_fac).resolve_left hpre)
  have ht_val : 4 * (u 0 ^ 4 - u 1 ^ 4) * t = 6 * (1 + Complex.I) * u 0 * u 1 := by
    have h2 : (1 + Complex.I) * (1 - Complex.I) = 2 := by ring_nf; rw [hI2]; ring
    linear_combination 2 * (1 + Complex.I) * hrel_t - (2 * t * (u 0 ^ 4 - u 1 ^ 4)) * h2
  refine ⟨4 * fC (u 0) (u 1) (u 2) (u 3) ^ 5 * (u 0 ^ 4 - u 1 ^ 4),
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 hC)) hu4_m, ?_⟩
  have hq1 : iotaUV 1 u = ![fC (u 0) (u 1) (u 2) (u 3) * u 0, fC (u 0) (u 1) (u 2) (u 3) * u 1, 0, 0] := by
    ext i; fin_cases i <;> simp [iotaUV, hA]
  rw [hq1]
  ext i; fin_cases i <;> simp [iotaUV, fR2, fQL2_2, fQL2_3]
  · ring
  · ring
  · linear_combination
      -(4 * fC (u 0) (u 1) (u 2) (u 3) ^ 5 * (u 0 ^ 4 - u 1 ^ 4)) * hv0_t +
      (fC (u 0) (u 1) (u 2) (u 3) ^ 5 * u 1 ^ 3) * ht_val
  · linear_combination
      -(4 * fC (u 0) (u 1) (u 2) (u 3) ^ 5 * (u 0 ^ 4 - u 1 ^ 4)) * hv1_t -
      (fC (u 0) (u 1) (u 2) (u 3) ^ 5 * u 0 ^ 3) * ht_val

private lemma iotaUV_invol_C0 (u : Fin 4 → ℂ) (hF : fF (u 0) (u 1) (u 2) (u 3) = 0)
    (hv' : u 2 ≠ 0 ∨ u 3 ≠ 0) (hA : fA (u 0) (u 1) (u 2) (u 3) ≠ 0)
    (hC : fC (u 0) (u 1) (u 2) (u 3) = 0) :
    iotaUV 1 u ≠ 0 ∧ ∃ c0 : ℂ, c0 ≠ 0 ∧ iotaUV 2 (iotaUV 1 u) = c0 • u := by
  have h1_nz : iotaUV 1 u ≠ 0 := by
    intro h
    rcases hv' with hv0 | hv1
    · have := congrFun h 2; simp [iotaUV] at this; exact hA (this.resolve_right hv0)
    · have := congrFun h 3; simp [iotaUV] at this; exact hA (this.resolve_right hv1)
  refine ⟨h1_nz, ?_⟩
  have hA_B : fA (u 0) (u 1) (u 2) (u 3) + fB (u 0) (u 1) (u 2) (u 3) = 0 := by
    unfold fF at hF; rw [hC] at hF; linear_combination hF
  have h1mI : (1 - Complex.I : ℂ) ≠ 0 := by
    intro hc; have := congrArg Complex.re hc; simp at this
  have hC' : u 0 * u 2 ^ 3 + u 1 * u 3 ^ 3 = 0 := by
    unfold fC at hC; exact (mul_eq_zero.mp hC).resolve_left h1mI
  have hv0 : u 2 ≠ 0 := by
    intro h; rw [h] at hC'
    have hv1 : u 3 ≠ 0 := hv'.resolve_left (not_not.mpr h)
    have hu1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination hC')).resolve_right (pow_ne_zero 3 hv1)
    apply hA; simp [fA, h, hu1]
  have hv1 : u 3 ≠ 0 := by
    intro h; rw [h] at hC'
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination hC')).resolve_right (pow_ne_zero 3 hv0)
    apply hA; simp [fA, h, hu0]
  set t := u 1 / u 2 ^ 3
  have hu1_t : u 1 = t * u 2 ^ 3 := by simp [t, div_mul_cancel₀ _ (pow_ne_zero 3 hv0)]
  have hu0_t : u 0 = -t * u 3 ^ 3 := by
    rw [hu1_t] at hC'
    have : u 2 ^ 3 * (u 0 + t * u 3 ^ 3) = 0 := by linear_combination hC'
    have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hv0)
    linear_combination this
  have ht_nz : t ≠ 0 := by
    intro ht; rw [ht] at hu0_t hu1_t; simp at hu0_t hu1_t; exact hA (by simp [fA, hu0_t, hu1_t])
  have hA_fac : fA (u 0) (u 1) (u 2) (u 3) =
      (1 + Complex.I) * t ^ 3 * u 2 * u 3 * (u 2 ^ 4 - u 3 ^ 4) * (u 2 ^ 4 + u 3 ^ 4) := by
    rw [hu0_t, hu1_t]; simp [fA]; ring
  have hv4_m : u 2 ^ 4 - u 3 ^ 4 ≠ 0 := by
    intro h; rw [h, mul_zero, zero_mul] at hA_fac; exact hA hA_fac
  have hv4_p : u 2 ^ 4 + u 3 ^ 4 ≠ 0 := by
    intro h; rw [h, mul_zero] at hA_fac; exact hA hA_fac
  have hrel_t : (1 + Complex.I) * t * (u 2 ^ 4 - u 3 ^ 4) = 3 * u 2 * u 3 := by
    have hAB_fac : t ^ 2 * u 2 * u 3 * (u 2 ^ 4 + u 3 ^ 4) *
        ((1 + Complex.I) * t * (u 2 ^ 4 - u 3 ^ 4) - 3 * u 2 * u 3) = 0 := by
      have : fA (u 0) (u 1) (u 2) (u 3) + fB (u 0) (u 1) (u 2) (u 3) =
          t ^ 2 * u 2 * u 3 * (u 2 ^ 4 + u 3 ^ 4) *
          ((1 + Complex.I) * t * (u 2 ^ 4 - u 3 ^ 4) - 3 * u 2 * u 3) := by
        rw [hu0_t, hu1_t]; simp [fA, fB]; ring
      rw [← this]; exact hA_B
    have hpre : t ^ 2 * u 2 * u 3 * (u 2 ^ 4 + u 3 ^ 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht_nz) hv0) hv1) hv4_p
    exact sub_eq_zero.mp ((mul_eq_zero.mp hAB_fac).resolve_left hpre)
  have ht_val : 4 * (u 2 ^ 4 - u 3 ^ 4) * t = 6 * (1 - Complex.I) * u 2 * u 3 := by
    have h2 : (1 - Complex.I) * (1 + Complex.I) = 2 := by ring_nf; rw [hI2]; ring
    linear_combination 2 * (1 - Complex.I) * hrel_t - (2 * t * (u 2 ^ 4 - u 3 ^ 4)) * h2
  refine ⟨4 * fA (u 0) (u 1) (u 2) (u 3) ^ 5 * (u 2 ^ 4 - u 3 ^ 4),
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 hA)) hv4_m, ?_⟩
  have hq1 : iotaUV 1 u = ![0, 0, fA (u 0) (u 1) (u 2) (u 3) * u 2, fA (u 0) (u 1) (u 2) (u 3) * u 3] := by
    ext i; fin_cases i <;> simp [iotaUV, hC]
  rw [hq1]
  ext i; fin_cases i <;> simp [iotaUV, fR1, fQL1_0, fQL1_1]
  · linear_combination
      -(4 * fA (u 0) (u 1) (u 2) (u 3) ^ 5 * (u 2 ^ 4 - u 3 ^ 4)) * hu0_t +
      (fA (u 0) (u 1) (u 2) (u 3) ^ 5 * u 3 ^ 3) * ht_val
  · linear_combination
      -(4 * fA (u 0) (u 1) (u 2) (u 3) ^ 5 * (u 2 ^ 4 - u 3 ^ 4)) * hu1_t -
      (fA (u 0) (u 1) (u 2) (u 3) ^ 5 * u 2 ^ 3) * ht_val
  · ring
  · ring

private lemma iotaUV_invol (u : Fin 4 → ℂ) (hu_nz : u ≠ 0)
    (hF : fF (u 0) (u 1) (u 2) (u 3) = 0) :
    ∀ j k : Fin 4, iotaUV j u ≠ 0 → iotaUV k (iotaUV j u) ≠ 0 →
      ∃ c : ℂ, c ≠ 0 ∧ iotaUV k (iotaUV j u) = c • u := by
  by_cases hu : u 0 = 0 ∧ u 1 = 0
  · have hv : u 2 ≠ 0 ∨ u 3 ≠ 0 := by
      by_contra h; push Not at h
      apply hu_nz; ext i; fin_cases i <;> simp [hu.1, hu.2, h.1, h.2]
    have heq : u = ![0, 0, u 2, u 3] := by ext i; fin_cases i <;> simp [hu.1, hu.2]
    rw [heq]
    rcases iotaUV_invol_L1 (u 2) (u 3) hv with ⟨k0, c0, hc0, h0⟩
    exact iotaUV_invol_of_one ![0, 0, u 2, u 3] (by simp [fF, fA, fB, fC]) 2 k0
      (iotaUV_2_ne_zero_on_L1 (u 2) (u 3) hv) ⟨c0, hc0, h0⟩
  · by_cases hv : u 2 = 0 ∧ u 3 = 0
    · have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by tauto
      have heq : u = ![u 0, u 1, 0, 0] := by ext i; fin_cases i <;> simp [hv.1, hv.2]
      rw [heq]
      rcases iotaUV_invol_L2 (u 0) (u 1) hu' with ⟨k0, c0, hc0, h0⟩
      exact iotaUV_invol_of_one ![u 0, u 1, 0, 0] (by simp [fF, fA, fB, fC]) 3 k0
        (iotaUV_3_ne_zero_on_L2 (u 0) (u 1) hu') ⟨c0, hc0, h0⟩
    · have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by tauto
      have hv' : u 2 ≠ 0 ∨ u 3 ≠ 0 := by tauto
      by_cases hA : fA (u 0) (u 1) (u 2) (u 3) = 0
      · by_cases hC : fC (u 0) (u 1) (u 2) (u 3) = 0
        · have hB : fB (u 0) (u 1) (u 2) (u 3) = 0 := by
            unfold fF at hF; rw [hA, hC] at hF; linear_combination hF
          have h1pI : (1 + Complex.I : ℂ) ≠ 0 := by
            intro hc; have := congrArg Complex.re hc; simp at this
          have h1mI : (1 - Complex.I : ℂ) ≠ 0 := by
            intro hc; have := congrArg Complex.re hc; simp at this
          have hA' : u 0 ^ 3 * u 2 + u 1 ^ 3 * u 3 = 0 := by
            unfold fA at hA; exact (mul_eq_zero.mp hA).resolve_left h1pI
          have hB' : u 0 ^ 2 * u 2 ^ 2 + u 1 ^ 2 * u 3 ^ 2 = 0 := by
            unfold fB at hB; linear_combination (-1 / 3 : ℂ) * hB
          have hC' : u 0 * u 2 ^ 3 + u 1 * u 3 ^ 3 = 0 := by
            unfold fC at hC; exact (mul_eq_zero.mp hC).resolve_left h1mI
          have h0_nz : iotaUV 0 u ≠ 0 := by
            rcases iotaUV_ne_zero_off_L1_L2 u hF hu' hv' with h1 | h0
            · exfalso; apply h1; ext i; fin_cases i <;> simp [iotaUV, hA, hC]
            · exact h0
          by_cases hu0 : u 0 = 0
          · have hu1 : u 1 ≠ 0 := hu'.resolve_left (not_not.mpr hu0)
            rw [hu0] at hA'
            have hv1 : u 3 = 0 := (mul_eq_zero.mp (by linear_combination hA')).resolve_left (pow_ne_zero 3 hu1)
            have hv0 : u 2 ≠ 0 := hv'.resolve_right (not_not.mpr hv1)
            have heq : u = ![0, u 1, u 2, 0] := by ext i; fin_cases i <;> simp [hu0, hv1]
            rw [heq]
            refine iotaUV_invol_of_one ![0, u 1, u 2, 0] (by rw [← heq]; exact hF) 0 0 (by rw [← heq]; exact h0_nz) ?_
            refine ⟨-(1 + Complex.I) ^ 4 * u 1 ^ 4 * u 2 ^ 4,
              mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 h1pI)) (pow_ne_zero 4 hu1)) (pow_ne_zero 4 hv0), ?_⟩
            ext i; fin_cases i <;> simp [iotaUV, fCtilde, fAtilde] <;> ring
          · by_cases hu1 : u 1 = 0
            · rw [hu1] at hA'
              have hv0 : u 2 = 0 := (mul_eq_zero.mp (by linear_combination hA')).resolve_left (pow_ne_zero 3 hu0)
              have hv1 : u 3 ≠ 0 := hv'.resolve_left (not_not.mpr hv0)
              have heq : u = ![u 0, 0, 0, u 3] := by ext i; fin_cases i <;> simp [hu1, hv0]
              rw [heq]
              refine iotaUV_invol_of_one ![u 0, 0, 0, u 3] (by rw [← heq]; exact hF) 0 0 (by rw [← heq]; exact h0_nz) ?_
              refine ⟨-(1 + Complex.I) ^ 4 * u 0 ^ 4 * u 3 ^ 4,
                mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 h1pI)) (pow_ne_zero 4 hu0)) (pow_ne_zero 4 hv1), ?_⟩
              ext i; fin_cases i <;> simp [iotaUV, fCtilde, fAtilde] <;> ring
            · have hv0 : u 2 ≠ 0 := by
                intro h; rw [h] at hC'
                have hv1 : u 3 ≠ 0 := hv'.resolve_left (not_not.mpr h)
                exact hu1 ((mul_eq_zero.mp (by linear_combination hC')).resolve_right (pow_ne_zero 3 hv1))
              have hv1 : u 3 ≠ 0 := by
                intro h; rw [h] at hC'
                exact hu0 ((mul_eq_zero.mp (by linear_combination hC')).resolve_right (pow_ne_zero 3 hv0))
              set r := u 1 / u 0
              have hu1_eq : u 1 = r * u 0 := by simp [r, div_mul_cancel₀ _ hu0]
              have hcross : u 0 ^ 2 * u 1 ^ 2 * u 2 * u 3 * (u 0 * u 3 - u 1 * u 2) = 0 := by
                linear_combination (u 1 ^ 2 * u 3 ^ 2) * hA' - (u 1 ^ 3 * u 3) * hB'
              have hcross0 : u 0 * u 3 = u 1 * u 2 :=
                sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left
                  (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu0) (pow_ne_zero 2 hu1)) hv0) hv1))
              have hv1_eq : u 3 = r * u 2 := by
                rw [hu1_eq] at hcross0
                have : u 0 * (u 3 - r * u 2) = 0 := by linear_combination hcross0
                exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu0)
              have hr4 : r ^ 4 = -1 := by
                rw [hu1_eq, hv1_eq] at hA'
                have : u 0 ^ 3 * u 2 * (1 + r ^ 4) = 0 := by linear_combination hA'
                have h1r4 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (pow_ne_zero 3 hu0) hv0)
                linear_combination h1r4
              have heq : u = ![u 0, r * u 0, u 2, r * u 2] := by
                ext i; fin_cases i <;> simp [hu1_eq, hv1_eq]
              rw [heq]
              rcases iotaUV_invol_Er (u 0) (u 2) r hu0 hv0 hr4 with ⟨k0, c0, hc0, h0⟩
              exact iotaUV_invol_of_one ![u 0, r * u 0, u 2, r * u 2] (by rw [← heq]; exact hF)
                0 k0 (by rw [← heq]; exact h0_nz) ⟨c0, hc0, h0⟩
        · rcases iotaUV_invol_A0 u hF hu' hA hC with ⟨h1_nz, h0⟩
          exact iotaUV_invol_of_one u hF 1 3 h1_nz h0
      · by_cases hC : fC (u 0) (u 1) (u 2) (u 3) = 0
        · rcases iotaUV_invol_C0 u hF hv' hA hC with ⟨h1_nz, h0⟩
          exact iotaUV_invol_of_one u hF 1 2 h1_nz h0
        · have h1_nz : iotaUV 1 u ≠ 0 := by
            intro h
            rcases hu' with hu0 | hu1
            · have := congrFun h 0; simp [iotaUV] at this; exact hC (this.resolve_right hu0)
            · have := congrFun h 1; simp [iotaUV] at this; exact hC (this.resolve_right hu1)
          refine iotaUV_invol_of_one u hF 1 1 h1_nz ?_
          refine ⟨fA (u 0) (u 1) (u 2) (u 3) ^ 3 * fC (u 0) (u 1) (u 2) (u 3) ^ 3,
            mul_ne_zero (pow_ne_zero 3 hA) (pow_ne_zero 3 hC), ?_⟩
          ext i; fin_cases i <;> simp [iotaUV, fA, fC] <;> ring

/-! Part 7: Fixed-point-free property for `τ = M ∘ ι` -/

private lemma tauUV_no_fixed_L1 (v0 v1 : ℂ) (hv : v0 ≠ 0 ∨ v1 ≠ 0) (μ : ℂ) :
    tauUV 2 ![0, 0, v0, v1] ≠ μ • ![0, 0, v0, v1] := by
  intro h
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [tauUV, swapM, iotaUV, fQL1_1, fR1] at h0 h2 h3
  have h6 : (6 - 6 * Complex.I : ℂ) ≠ 0 := by
    intro hc; have := congrArg Complex.re hc; simp at this
  rcases h0 with (h6' | hv0) | hv1
  · exact h6 h6'
  · have hv1 : v1 ≠ 0 := hv.resolve_left (not_not.mpr hv0)
    rw [hv0] at h2
    simp [hv1] at h2
  · have hv0 : v0 ≠ 0 := hv.resolve_right (not_not.mpr hv1)
    rw [hv1] at h3
    simp [hv0] at h3

private lemma tauUV_no_fixed_L2 (u0 u1 : ℂ) (hu : u0 ≠ 0 ∨ u1 ≠ 0) (μ : ℂ) :
    tauUV 3 ![u0, u1, 0, 0] ≠ μ • ![u0, u1, 0, 0] := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [tauUV, swapM, iotaUV, fQL2_3, fR2] at h0 h1 h2
  have h6 : (6 + 6 * Complex.I : ℂ) ≠ 0 := by
    intro hc; have := congrArg Complex.re hc; simp at this
  rcases h2 with (h6' | hu0) | hu1
  · exact h6 h6'
  · have hu1 : u1 ≠ 0 := hu.resolve_left (not_not.mpr hu0)
    rw [hu0] at h0
    simp [hu1] at h0
  · have hu0 : u0 ≠ 0 := hu.resolve_right (not_not.mpr hu1)
    rw [hu1] at h1
    simp [hu0] at h1

private lemma swap_eig_pair {a b α μ : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) (hμ : μ ≠ 0)
    (h1 : α * b = μ * a) (h2 : α * a = μ * b) :
    a ≠ 0 ∧ (b = a ∧ α = μ ∨ b = -a ∧ α = -μ) := by
  have ha : a ≠ 0 := by
    intro ha0; rw [ha0, mul_zero] at h1 h2
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha0)
    exact (mul_ne_zero hμ hb) h2.symm
  have hsq : (α - μ) * (α + μ) * a = 0 := by
    linear_combination α * h2 + μ * h1
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right ha) with hm | hp
  · have hα : α = μ := sub_eq_zero.mp hm
    rw [hα] at h1
    have hb : b = a := (mul_left_cancel₀ hμ h1)
    exact ⟨ha, Or.inl ⟨hb, hα⟩⟩
  · have hα : α = -μ := eq_neg_of_add_eq_zero_left hp
    rw [hα] at h1
    have hb : b = -a := by
      have : μ * (b + a) = 0 := by linear_combination -h1
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left hμ)
    exact ⟨ha, Or.inr ⟨hb, hα⟩⟩

private lemma tauUV_no_fixed_off_L1_L2 (u : Fin 4 → ℂ) (hF : fF (u 0) (u 1) (u 2) (u 3) = 0)
    (hu : u 0 ≠ 0 ∨ u 1 ≠ 0) (hv : u 2 ≠ 0 ∨ u 3 ≠ 0)
    (k : Fin 4) (hk_idx : k = 0 ∨ k = 1) (hk : tauUV k u ≠ 0) (μ : ℂ) :
    tauUV k u ≠ μ • u := by
  intro hfix
  have hμ : μ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hfix; exact hk hfix
  have hpair : ∃ α β : ℂ,
      α * u 1 = μ * u 0 ∧ α * u 0 = μ * u 1 ∧ β * u 3 = μ * u 2 ∧ β * u 2 = μ * u 3 := by
    rcases hk_idx with rfl | rfl
    · refine ⟨fCtilde (u 0) (u 1) (u 2) (u 3), fAtilde (u 0) (u 1) (u 2) (u 3), ?_, ?_, ?_, ?_⟩
      · simpa [tauUV, swapM, iotaUV] using congrFun hfix 0
      · simpa [tauUV, swapM, iotaUV] using congrFun hfix 1
      · simpa [tauUV, swapM, iotaUV] using congrFun hfix 2
      · simpa [tauUV, swapM, iotaUV] using congrFun hfix 3
    · refine ⟨fC (u 0) (u 1) (u 2) (u 3), fA (u 0) (u 1) (u 2) (u 3), ?_, ?_, ?_, ?_⟩
      · simpa [tauUV, swapM, iotaUV] using congrFun hfix 0
      · simpa [tauUV, swapM, iotaUV] using congrFun hfix 1
      · simpa [tauUV, swapM, iotaUV] using congrFun hfix 2
      · simpa [tauUV, swapM, iotaUV] using congrFun hfix 3
  rcases hpair with ⟨α, β, h0, h1, h2, h3⟩
  rcases swap_eig_pair hu hμ h0 h1 with ⟨hu0, hsu⟩
  rcases swap_eig_pair hv hμ h2 h3 with ⟨hv0, hsv⟩
  -- Case split on signs of (u1/u0, v1/v0)
  have hsame : (u 1 = u 0 ∧ u 3 = u 2) ∨ (u 1 = -u 0 ∧ u 3 = -u 2) := by
    rcases hsu with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> rcases hsv with ⟨hv1, _⟩ | ⟨hv1, _⟩
    · exact Or.inl ⟨hu1, hv1⟩
    · exfalso
      rw [hu1, hv1] at hF
      have : -6 * u 0 ^ 2 * u 2 ^ 2 = 0 := by simp [fF, fA, fB, fC] at hF; linear_combination hF
      exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0)) (pow_ne_zero 2 hv0)) this
    · exfalso
      rw [hu1, hv1] at hF
      have : -6 * u 0 ^ 2 * u 2 ^ 2 = 0 := by simp [fF, fA, fB, fC] at hF; linear_combination hF
      exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0)) (pow_ne_zero 2 hv0)) this
    · exact Or.inr ⟨hu1, hv1⟩
  -- In both same-sign cases, A != 0 and C != 0, so tauUV 1 u != 0 and A = C!
  have h1pI : (1 + Complex.I : ℂ) ≠ 0 := by
    intro hc; have := congrArg Complex.re hc; simp at this
  have h1mI : (1 - Complex.I : ℂ) ≠ 0 := by
    intro hc; have := congrArg Complex.re hc; simp at this
  have hAC_vals : fA (u 0) (u 1) (u 2) (u 3) = 2 * (1 + Complex.I) * u 0 ^ 3 * u 2 ∧
      fB (u 0) (u 1) (u 2) (u 3) = -6 * u 0 ^ 2 * u 2 ^ 2 ∧
      fC (u 0) (u 1) (u 2) (u 3) = 2 * (1 - Complex.I) * u 0 * u 2 ^ 3 := by
    rcases hsame with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
      (rw [hu1, hv1]; refine ⟨?_, ?_, ?_⟩ <;> simp [fA, fB, fC] <;> ring)
  have hA_nz : fA (u 0) (u 1) (u 2) (u 3) ≠ 0 := by
    rw [hAC_vals.1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1pI) (pow_ne_zero 3 hu0)) hv0
  have hC_nz : fC (u 0) (u 1) (u 2) (u 3) ≠ 0 := by
    rw [hAC_vals.2.2]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1mI) hu0) (pow_ne_zero 3 hv0)
  have h1_nz : iotaUV 1 u ≠ 0 := by
    intro hz; have := congrFun hz 0; simp [iotaUV] at this; exact hC_nz (this.resolve_right hu0)
  have hk_iota_nz : iotaUV k u ≠ 0 := by
    intro hz; exact hk ((swapM_eq_zero _).mpr hz)
  rcases iotaUV_compat u hF 1 k h1_nz hk_iota_nz with ⟨c1, hc1, h1eq⟩
  have hfix1 : tauUV 1 u = (c1 * μ) • u := by
    unfold tauUV
    rw [h1eq, swapM_smul]
    change c1 • tauUV k u = _
    rw [hfix, smul_smul]
  have hA_eq_C : fA (u 0) (u 1) (u 2) (u 3) = fC (u 0) (u 1) (u 2) (u 3) := by
    have hf0 := congrFun hfix1 0
    have hf2 := congrFun hfix1 2
    simp [tauUV, swapM, iotaUV] at hf0 hf2
    rcases hsame with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
    · rw [hu1] at hf0; rw [hv1] at hf2
      have hCeq : fC (u 0) (u 0) (u 2) (u 3) = c1 * μ := mul_right_cancel₀ hu0 hf0
      have hAeq : fA (u 0) (u 1) (u 2) (u 2) = c1 * μ := mul_right_cancel₀ hv0 hf2
      rw [hv1] at hCeq; rw [hu1] at hAeq
      rw [hu1, hv1]
      exact hAeq.trans hCeq.symm
    · rw [hu1] at hf0; rw [hv1] at hf2
      have hCeq : fC (u 0) (-u 0) (u 2) (u 3) = -(c1 * μ) := by
        have : (fC (u 0) (-u 0) (u 2) (u 3) + c1 * μ) * u 0 = 0 := by linear_combination -hf0
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_right hu0)
      have hAeq : fA (u 0) (u 1) (u 2) (-u 2) = -(c1 * μ) := by
        have : (fA (u 0) (u 1) (u 2) (-u 2) + c1 * μ) * u 2 = 0 := by linear_combination -hf2
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_right hv0)
      rw [hv1] at hCeq; rw [hu1] at hAeq
      rw [hu1, hv1]
      exact hAeq.trans hCeq.symm
  -- Now A = C and 2A + B = 0 give 9*I*u0^2 = 8*I*u0^2 -> contradiction!
  have hvsq : u 2 ^ 2 = Complex.I * u 0 ^ 2 := by
    rw [hAC_vals.1, hAC_vals.2.2] at hA_eq_C
    have hfac : 2 * u 0 * u 2 * ((1 + Complex.I) * u 0 ^ 2 - (1 - Complex.I) * u 2 ^ 2) = 0 := by
      linear_combination hA_eq_C
    have hrel : (1 + Complex.I) * u 0 ^ 2 = (1 - Complex.I) * u 2 ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hu0) hv0))
    have hmul : (1 + Complex.I) * ((1 + Complex.I) * u 0 ^ 2) = (1 + Complex.I) * ((1 - Complex.I) * u 2 ^ 2) :=
      congrArg ((1 + Complex.I) * ·) hrel
    have h1 : (1 + Complex.I) * (1 + Complex.I) = 2 * Complex.I := by ring_nf; rw [hI2]; ring
    have h2 : (1 + Complex.I) * (1 - Complex.I) = 2 := by ring_nf; rw [hI2]; ring
    linear_combination (-1 / 2 : ℂ) * hmul + (1 / 2 * u 0 ^ 2) * h1 - (1 / 2 * u 2 ^ 2) * h2
  have hlin : 3 * u 2 = 2 * (1 + Complex.I) * u 0 := by
    unfold fF at hF
    rw [← hA_eq_C, hAC_vals.1, hAC_vals.2.1] at hF
    have hfac : 2 * u 0 ^ 2 * u 2 * (2 * (1 + Complex.I) * u 0 - 3 * u 2) = 0 := by
      linear_combination hF
    have hrel := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0)) hv0))
    exact hrel.symm
  have hsq : 9 * u 2 ^ 2 = 8 * Complex.I * u 0 ^ 2 := by
    have h1 : (3 * u 2) ^ 2 = (2 * (1 + Complex.I) * u 0) ^ 2 := congrArg (· ^ 2) hlin
    have h2 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; rw [hI2]; ring
    linear_combination h1 + (4 * u 0 ^ 2) * h2
  have hcontra : Complex.I * u 0 ^ 2 = 0 := by
    linear_combination 9 * hvsq.symm + hsq
  exact (mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 hu0)) hcontra

private lemma tauUV_no_fixed (u : Fin 4 → ℂ) (hu_nz : u ≠ 0)
    (hF : fF (u 0) (u 1) (u 2) (u 3) = 0)
    (k : Fin 4) (hk : tauUV k u ≠ 0) (μ : ℂ) :
    tauUV k u ≠ μ • u := by
  have hk_iota : iotaUV k u ≠ 0 := by
    intro hz; exact hk (by unfold tauUV; rw [hz]; ext i; fin_cases i <;> rfl)
  by_cases hu : u 0 = 0 ∧ u 1 = 0
  · have hv : u 2 ≠ 0 ∨ u 3 ≠ 0 := by
      by_contra h; push Not at h
      apply hu_nz; ext i; fin_cases i <;> simp [hu.1, hu.2, h.1, h.2]
    have heq : u = ![0, 0, u 2, u 3] := by ext i; fin_cases i <;> simp [hu.1, hu.2]
    have h2 : iotaUV 2 u ≠ 0 := by rw [heq]; exact iotaUV_2_ne_zero_on_L1 (u 2) (u 3) hv
    rcases iotaUV_compat u hF 2 k h2 hk_iota with ⟨c, hc, hceq⟩
    intro hfix
    have hfix2 : tauUV 2 u = (c * μ) • u := by
      unfold tauUV; rw [hceq, swapM_smul]
      change c • tauUV k u = _; rw [hfix, smul_smul]
    rw [heq] at hfix2
    exact tauUV_no_fixed_L1 (u 2) (u 3) hv (c * μ) hfix2
  · by_cases hv : u 2 = 0 ∧ u 3 = 0
    · have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by tauto
      have heq : u = ![u 0, u 1, 0, 0] := by ext i; fin_cases i <;> simp [hv.1, hv.2]
      have h3 : iotaUV 3 u ≠ 0 := by rw [heq]; exact iotaUV_3_ne_zero_on_L2 (u 0) (u 1) hu'
      rcases iotaUV_compat u hF 3 k h3 hk_iota with ⟨c, hc, hceq⟩
      intro hfix
      have hfix3 : tauUV 3 u = (c * μ) • u := by
        unfold tauUV; rw [hceq, swapM_smul]
        change c • tauUV k u = _; rw [hfix, smul_smul]
      rw [heq] at hfix3
      exact tauUV_no_fixed_L2 (u 0) (u 1) hu' (c * μ) hfix3
    · have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by tauto
      have hv' : u 2 ≠ 0 ∨ u 3 ≠ 0 := by tauto
      rcases iotaUV_ne_zero_off_L1_L2 u hF hu' hv' with h1 | h0
      · rcases iotaUV_compat u hF 1 k h1 hk_iota with ⟨c, _, hceq⟩
        intro hfix
        have hfix1 : tauUV 1 u = (c * μ) • u := by
          unfold tauUV; rw [hceq, swapM_smul]
          change c • tauUV k u = _; rw [hfix, smul_smul]
        have h1_tau : tauUV 1 u ≠ 0 := by
          intro hz; exact h1 ((swapM_eq_zero _).mp hz)
        exact tauUV_no_fixed_off_L1_L2 u hF hu' hv' 1 (Or.inr rfl) h1_tau (c * μ) hfix1
      · rcases iotaUV_compat u hF 0 k h0 hk_iota with ⟨c, _, hceq⟩
        intro hfix
        have hfix0 : tauUV 0 u = (c * μ) • u := by
          unfold tauUV; rw [hceq, swapM_smul]
          change c • tauUV k u = _; rw [hfix, smul_smul]
        have h0_tau : tauUV 0 u ≠ 0 := by
          intro hz; exact h0 ((swapM_eq_zero _).mp hz)
        exact tauUV_no_fixed_off_L1_L2 u hF hu' hv' 0 (Or.inl rfl) h0_tau (c * μ) hfix0

/-! Part 8: Assembly back to `(x, y, z, w)` coordinates -/

theorem main_proof :
    (∀ k i, (chart k i).IsHomogeneous (chartDeg k)) ∧
    (∀ v : Fin 4 → ℂ, v ≠ 0 → ∑ i, v i ^ 4 = 0 → ∃ k, evalChart k v ≠ 0) ∧
    (∀ v : Fin 4 → ℂ, ∑ i, v i ^ 4 = 0 → ∀ j k, evalChart j v ≠ 0 → evalChart k v ≠ 0 →
      ∃ c : ℂ, c ≠ 0 ∧ evalChart j v = c • evalChart k v) ∧
    (∀ k, ∀ v : Fin 4 → ℂ, ∑ i, v i ^ 4 = 0 → ∑ i, (evalChart k v i) ^ 4 = 0) ∧
    (∀ v : Fin 4 → ℂ, v ≠ 0 → ∑ i, v i ^ 4 = 0 → ∀ j k,
      evalChart j v ≠ 0 → evalChart k (evalChart j v) ≠ 0 →
      ∃ c : ℂ, c ≠ 0 ∧ evalChart k (evalChart j v) = c • v) ∧
    (∀ v : Fin 4 → ℂ, v ≠ 0 → ∑ i, v i ^ 4 = 0 → ∀ k, evalChart k v ≠ 0 →
      ∀ μ : ℂ, evalChart k v ≠ μ • v) := by
  refine ⟨isHomogeneous_chart, ?_, ?_, ?_, ?_, ?_⟩
  · -- Base-point-free
    intro v hv hX
    have hu_nz : Tmat.mulVec v ≠ 0 := (Tmat_mulVec_ne_zero v).mpr hv
    have hF := (fermat_iff_fF v).mp hX
    rcases iotaUV_exists_ne_zero (Tmat.mulVec v) hu_nz hF with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [evalChart_eq, TinvMat_mulVec_ne_zero]
    unfold tauUV
    rwa [swapM_ne_zero]
  · -- Compatibility on overlaps
    intro v hX j k hj hk
    rw [evalChart_eq, TinvMat_mulVec_ne_zero] at hj hk
    have hj' : iotaUV j (Tmat.mulVec v) ≠ 0 := (swapM_ne_zero _).mp hj
    have hk' : iotaUV k (Tmat.mulVec v) ≠ 0 := (swapM_ne_zero _).mp hk
    rcases iotaUV_compat (Tmat.mulVec v) ((fermat_iff_fF v).mp hX) j k hj' hk' with ⟨c, hc, hceq⟩
    refine ⟨c, hc, ?_⟩
    rw [evalChart_eq, evalChart_eq]
    unfold tauUV
    rw [hceq, swapM_smul, Matrix.mulVec_smul]
  · -- Preserves X
    intro k v hX
    rw [fermat_iff_fF, evalChart_eq, T_Tinv]
    unfold tauUV
    rw [fF_swapM]
    exact fF_iotaUV k (Tmat.mulVec v) ((fermat_iff_fF v).mp hX)
  · -- Involution
    intro v hv hX j k hj hk
    set u := Tmat.mulVec v
    have hu_nz : u ≠ 0 := (Tmat_mulVec_ne_zero v).mpr hv
    have hF : fF (u 0) (u 1) (u 2) (u 3) = 0 := (fermat_iff_fF v).mp hX
    rw [evalChart_eq, TinvMat_mulVec_ne_zero] at hj
    have hj_i : iotaUV j u ≠ 0 := (swapM_ne_zero _).mp hj
    rw [evalChart_eq, evalChart_eq, T_Tinv, TinvMat_mulVec_ne_zero] at hk
    rcases iotaUV_swapM k (iotaUV j u) with ⟨s, hs, hswap_k⟩
    have htau_comp : tauUV k (tauUV j u) = s • iotaUV k (iotaUV j u) := by
      unfold tauUV
      rw [hswap_k, swapM_smul, swapM_swapM]
    have hs_nz : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hk_i : iotaUV k (iotaUV j u) ≠ 0 := by
      intro hz; rw [htau_comp, hz, smul_zero] at hk; exact hk rfl
    rcases iotaUV_invol u hu_nz hF j k hj_i hk_i with ⟨c, hc, hceq⟩
    refine ⟨s * c, mul_ne_zero hs_nz hc, ?_⟩
    rw [evalChart_eq, evalChart_eq, T_Tinv, htau_comp, hceq, smul_smul, Matrix.mulVec_smul, Tinv_T]
  · -- Fixed-point-free
    intro v hv hX k hk μ hfix
    set u := Tmat.mulVec v
    have hu_nz : u ≠ 0 := (Tmat_mulVec_ne_zero v).mpr hv
    have hF : fF (u 0) (u 1) (u 2) (u 3) = 0 := (fermat_iff_fF v).mp hX
    rw [evalChart_eq, TinvMat_mulVec_ne_zero] at hk
    have hfix_u : tauUV k u = μ • u := by
      have h1 := congrArg (Tmat.mulVec) hfix
      rw [evalChart_eq, T_Tinv, Matrix.mulVec_smul] at h1
      exact h1
    exact tauUV_no_fixed u hu_nz hF k hk μ hfix_u

end OMA.P_mo_322561_c3

theorem OMA.solution : type_of% @OMA.S_mo_322561_c3.main :=
  OMA.P_mo_322561_c3.main_proof
