import OMAStatements.S_mo_372469_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_372469_c2
open scoped NNReal

private def proj {m : ℕ} (x y w : Fin m → ℝ) : ℝ × ℝ :=
  (∑ j, w j * x j, ∑ j, w j * y j)

private lemma proj_meas {m : ℕ} (x y : Fin m → ℝ) : Measurable (proj x y) := by
  unfold proj
  fun_prop

private lemma cf {m : ℕ} (x y : Fin m → ℝ) (v : ℝ≥0)
    (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual ((Measure.pi (fun _ : Fin m => gaussianReal 0 v)).map (proj x y)) L =
      Complex.exp (-((v : ℝ) * (∑ j, (x j * L (1,0) + y j * L (0,1)) ^ 2) : ℝ) / 2) := by
  let t := fun j => x j * L (1,0) + y j * L (0,1)
  have h (w : Fin m → ℝ) : L (proj x y w) = ∑ j, t j * w j := by
    rw [show proj x y w = (∑ j, w j * x j) • ((1,0) : ℝ × ℝ) +
        (∑ j, w j * y j) • ((0,1) : ℝ × ℝ) by ext <;> simp [proj]]
    simp only [map_add, map_smul, smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold t
    ring
  rw [charFunDual_apply, integral_map (proj_meas x y).aemeasurable (by fun_prop)]
  simp_rw [h, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun j (z : ℝ) => Complex.exp (↑(t j * z) * Complex.I))]
  have e (j : Fin m) : (∫ z : ℝ, Complex.exp (↑(t j * z) * Complex.I) ∂gaussianReal 0 v) =
      Complex.exp (-(v : ℂ) * (t j : ℂ) ^ 2 / 2) := by
    simpa [charFun_apply_real, sub_eq_add_neg, neg_div, neg_mul] using
      (charFun_gaussianReal (μ := 0) (v := v) (t j))
  simp_rw [e]
  rw [← Complex.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]
  simp [t, neg_mul]

private lemma quad {m : ℕ} (x y : Fin m → ℝ) (v a b c s t : ℝ)
    (ha : a ^ 2 = v * ∑ j, x j ^ 2)
    (hb : a * b = v * ∑ j, x j * y j)
    (hc : c ^ 2 = v * (∑ j, y j ^ 2) - b ^ 2) :
    v * (∑ j, (x j * s + y j * t) ^ 2) = (a * s + b * t) ^ 2 + (c * t) ^ 2 := by
  have h (j : Fin m) : (x j * s + y j * t) ^ 2 =
      x j ^ 2 * s ^ 2 + x j * y j * (2 * s * t) + y j ^ 2 * t ^ 2 := by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [show (a * s + b * t) ^ 2 + (c * t) ^ 2 =
      a ^ 2 * s ^ 2 + a * b * (2 * s * t) + (b ^ 2 + c ^ 2) * t ^ 2 by ring,
    ha, hb, hc]
  ring

private lemma angleLaw (n m : ℕ) (x y : Fin m → ℝ) (v : ℝ≥0) :
    (rows n m v).map (fun W =>
      theta (fun i => ∑ j, W i j * x j) (fun i => ∑ j, W i j * y j)) =
    (Measure.pi fun _ : Fin n =>
      (Measure.pi (fun _ : Fin m => gaussianReal 0 v)).map (proj x y)).map
        (fun p => theta (fun i => (p i).1) (fun i => (p i).2)) := by
  rw [← Measure.pi_map_pi (μ := fun _ : Fin n => Measure.pi fun _ : Fin m => gaussianReal 0 v)
    (f := fun _ => proj x y) (fun _ => (proj_meas x y).aemeasurable)]
  rw [Measure.map_map (by unfold theta; fun_prop) (by unfold proj; fun_prop)]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_372469_c2.main := by
  intro m n hm _ x y hx _ v a b c
  have hv : 0 < (v : ℝ) := by unfold v; positivity
  have hxx : 0 < ∑ j, x j ^ 2 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
  have ha : a ^ 2 = (v : ℝ) * ∑ j, x j ^ 2 := Real.sq_sqrt (mul_pos hv hxx).le
  have hap : 0 < a := Real.sqrt_pos.2 (mul_pos hv hxx)
  have hb : a * b = (v : ℝ) * ∑ j, x j * y j := by
    unfold b
    field_simp
  have hc : c ^ 2 = (v : ℝ) * (∑ j, y j ^ 2) - b ^ 2 := by
    apply Real.sq_sqrt
    apply sub_nonneg.mpr
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hap)
    rw [← mul_pow, hb, ha, mul_pow]
    convert mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y)
      (sq_nonneg (v : ℝ)) using 1 <;> ring
  have hr : (Measure.pi (fun _ : Fin m => gaussianReal 0 v)).map (proj x y) =
      (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)).map (proj ![a,0] ![b,c]) := by
    apply Measure.ext_of_charFunDual
    funext L
    rw [cf, cf]
    have h := quad x y v a b c (L (1,0)) (L (0,1)) ha hb hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
      zero_add, NNReal.coe_one, one_mul, h]
  rw [angleLaw, hr, ← angleLaw]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
    add_zero, mul_comm]
