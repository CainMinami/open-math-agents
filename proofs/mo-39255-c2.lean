import OMAStatements.S_mo_39255_c2

namespace OMA.S_mo_39255_c2
open Polynomial Complex Filter
open scoped Topology ComplexConjugate
noncomputable section

variable {n : ℕ}

private lemma convolution (c : ℤ → ℂ) (w : Fin n → ℂ) (j : Fin n) :
    ((∑ k : Fin n, monomial k.val (w k)) * symbol n c).coeff (n + j.val) =
      ∑ k, w k * c ((k.val : ℤ) - j.val) := by
  rw [Finset.sum_mul, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  let r := n + j.val - k.val
  rw [show n + j.val = r + k.val by dsimp [r]; omega, coeff_monomial_mul]
  have hr : r ∈ Finset.range (2*n+1) := by simp only [Finset.mem_range, r]; omega
  simp [symbol, finsetSum_coeff, coeff_monomial, hr,
    show (n : ℤ) - r = (k.val : ℤ) - j.val by dsimp [r]; omega]

private lemma row_eq (d v : Fin n → ℂ) (c : ℤ → ℂ) (w : Fin n → ℂ) (j : Fin n) :
    applyRow d v (symbol n c) w j = ∑ k, w k * structured d v c k j := by
  simp only [applyRow, convolution]
  simp only [structured, Matrix.of_apply, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

private lemma sweep_eq (d v : Fin n → ℂ) (c : ℤ → ℂ) :
    sweep d v (symbol n c) = BirdDet.Spec.stepEntry (structured d v c) := by
  funext F
  ext i j
  rw [sweep, Matrix.of_apply, row_eq, BirdDet.Spec.stepEntry_eq, Matrix.of_apply]
  have split (k : Fin n) :
      (if i = k then -(∑ r ∈ Finset.Ioi i, F r r) else if i < k then F i k else 0) =
      (if i = k then -(∑ r ∈ Finset.Ioi i, F r r) else 0) +
      (if i < k then F i k else 0) := by
    by_cases h : i = k <;> simp [h]
  simp_rw [split, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  simp [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

/- Mathlib 公开的 Bird 正确性定理使用扁平数组。将其递推指标转回 Fin n。 -/
private lemma tail_sum (i : Fin n) (f : ℕ → ℂ) :
    BirdDet.sumFrom n (i.val + 1) f = ∑ k ∈ Finset.Ioi i, f k.val := by
  have aux (lo : ℕ) : BirdDet.sumFrom n lo f = ∑ k ∈ Finset.Ico lo n, f k := by
    induction lo using BirdDet.sumFrom_induct n with
    | step lo hlo ih => rw [BirdDet.sumFrom_step n lo f hlo, ih,
        ← Finset.sum_eq_sum_Ico_succ_bot hlo f]
    | stop lo hlo => rw [BirdDet.sumFrom_stop n lo f hlo, Finset.Ico_eq_empty hlo, Finset.sum_empty]
  rw [aux, show Finset.Ico (i.val+1) n = (Finset.range n).filter (i.val < ·) by
    ext k; simp; omega, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
  simp [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

private lemma bird (A : Matrix (Fin n) (Fin n) ℂ) :
    A.det = BirdDet.Spec.birdDet A := by
  let B := Array.ofFn fun k : Fin (n*n) => A k.divNat k.modNat
  have hb : B.size = n*n := Array.size_ofFn
  have ha : Matrix.ofArray B hb = A := Matrix.ofArray_ofFn A
  have lookup (i j : Fin n) : BirdDet.get n B i.val j.val = A i j := by
    rw [BirdDet.get_eq, ← ha, Matrix.ofArray_eq_of_getD]; rfl
  have agree (t : ℕ) (i j : Fin n) :
      (BirdDet.stepEntry n B)^[t] (BirdDet.get n B) i.val j.val =
      (BirdDet.Spec.stepEntry A)^[t] A i j := by
    induction t generalizing i j with
    | zero => exact lookup i j
    | succ t ih =>
      simp_rw [Function.iterate_succ_apply', BirdDet.stepEntry_eq, BirdDet.Spec.stepEntry_eq,
        tail_sum, ih, Matrix.of_apply, lookup]
  have e := BirdDet.det_eq_birdDet B hb
  rw [ha] at e
  rw [e]
  cases n with
  | zero => rfl
  | succ m =>
    rw [BirdDet.birdDet_succ, BirdDet.Spec.birdDetSpec_succ, ← agree m 0 0]
    rfl

private lemma evaluate (n : ℕ) (d v : Fin n → ℂ) (c : ℤ → ℂ) :
    (structured d v c).det = value n d v c := by
  rw [bird]
  cases n with
  | zero => rfl
  | succ m =>
    have init : (Matrix.of fun i => applyRow d v (symbol (m+1) c)
        (fun k => if i = k then 1 else 0)) = structured d v c := by
      ext i j
      simp [row_eq, ite_mul]
    simp only [value, init, sweep_eq, BirdDet.Spec.birdDetSpec_succ]

private lemma skew (t x : ℝ) : kernel t (-x) = -conj (kernel t x) := by
  by_cases hx : x = 0
  · simp [hx, kernel]
  simp [kernel, hx, ← Complex.exp_conj, neg_mul, div_neg]

private lemma original (α β t : ℝ) (n : ℕ) (a h : ℝ) :
    (G n a h α β t).det = value n
      (fun i => (grid a h i : ℂ) + I * α)
      (fun j => β * kernel t (grid a h j + α))
      (fun k => -β * kernel t (h * k)) := by
  rw [← evaluate]
  congr 1
  ext i j
  have hdiff : grid a h i - grid a h j = h * (↑((i.val : ℤ) - j.val) : ℝ) := by
    simp [grid]; ring
  simp only [G, structured, Matrix.of_apply, hdiff]
  simp only [neg_mul, sub_eq_add_neg]
  split <;> simp_all

private lemma integral_form (t x : ℝ) :
    kernel t x = I * ∫ u : ℝ in 0..t, exp (I * x * u) := by
  by_cases hx : x = 0
  · simp [kernel, hx, intervalIntegral.integral_const]
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [integral_exp_mul_complex (mul_ne_zero I_ne_zero hxc), kernel, if_neg hx]
  simp only [ofReal_zero, mul_zero, exp_zero, ofReal_mul, ← mul_assoc]
  field_simp

private lemma kernel_bound {t : ℝ} (ht : 0 < t) (x : ℝ) : ‖kernel t x‖ ≤ t := by
  rw [integral_form, norm_mul, norm_I, one_mul]
  simpa only [sub_zero, abs_of_pos ht, one_mul] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (f := fun u : ℝ => exp (I * x * u)) (C := 1)
      (fun u _ => by rw [mul_assoc, ← ofReal_mul, norm_exp_I_mul_ofReal]))

private lemma kernel_lipschitz {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖kernel t x - kernel t y‖ ≤ t^2 * |x - y| := by
  have hi (z : ℝ) : IntervalIntegrable (fun u : ℝ => exp (I * z * u)) MeasureTheory.volume 0 t :=
    (by fun_prop : Continuous (fun u : ℝ => exp (I * z * u))).intervalIntegrable _ _
  rw [integral_form, integral_form, ← mul_sub, norm_mul, norm_I, one_mul,
    ← intervalIntegral.integral_sub (hi x) (hi y)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |x-y| * t) ?_).trans ?_
  · intro u hu
    rw [Set.uIoc_of_le ht.le] at hu
    have he : exp (I * x * u) - exp (I * y * u) =
        (exp (I * (↑((x-y)*u) : ℂ)) - 1) * exp (I * (↑(y*u) : ℂ)) := by
      rw [sub_mul, one_mul, ← exp_add, ofReal_mul, ofReal_mul, ofReal_sub]
      congr 2 <;> ring
    rw [he, norm_mul, norm_exp_I_mul_ofReal, mul_one]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu.1]
    exact mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)
  · rw [sub_zero, abs_of_pos ht]; exact le_of_eq (by ring)

private lemma row_bound (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A.det‖ ≤ ∏ i, ∑ j, ‖A i j‖ := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply', Fintype.prod_sum]
  let f (g : Fin n → Fin n) := ∏ i, ‖A i (g i)‖
  let e : Equiv.Perm (Fin n) → (Fin n → Fin n) := fun σ => ⇑σ
  have he : Function.Injective e := fun _ _ h => Equiv.ext (congrFun h)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ = ∑ g ∈ Finset.univ.image e, f g := by
      rw [Finset.sum_image he.injOn]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp [h, norm_prod, e, f]
    _ ≤ ∑ g, f g := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun g _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _

private def diff (m : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) ℂ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i.val = j.val+1 then 1 else 0)

private lemma diff_det (m : ℕ) : (diff m).det = 1 := by
  have h : (diff m).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [diff, ne_of_lt hij, show i.val ≠ j.val+1 by omega]
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp [diff]

private lemma diff_head (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (j : Fin (n+1)) :
    (diff n * A) 0 j = A 0 j := by
  simp [Matrix.mul_apply, diff, ite_mul]

private lemma diff_tail (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin n) (j : Fin (n+1)) :
    (diff n * A) i.succ j = A i.succ j - A i.castSucc j := by
  have eq (k : Fin (n+1)) : i.succ.val = k.val + 1 ↔ i.castSucc = k := by
    simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, diff, Matrix.of_apply, eq, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]


/- 相邻行相减消去 dyadic 项，Toeplitz 项变为步长量级的一阶差分。 -/
private lemma estimate (m : ℕ) (α β t L : ℝ) (ht : 0 < t) (hL : 0 < L) :
    ‖(G (m+1) 0 (L / (m+1 : ℝ)) α β t).det‖ ≤
      ((L + |α|) + (m+1 : ℝ) * (2 * |β| * t)) *
        (2 * (L + |α|) + |β| * t^2 * L)^m := by
  let h := L / (m+1 : ℝ)
  let x : Fin (m+1) → ℝ := grid 0 h
  let D (i j : Fin (m+1)) : ℂ := if i = j then (x i : ℂ) + I * α else 0
  let A := G (m+1) 0 h α β t
  have hh : 0 < h := by unfold h; positivity
  have hstep : h * (m+1 : ℝ) = L := div_mul_cancel₀ _ (by positivity)
  have diag (i : Fin (m+1)) : ∑ j, ‖D i j‖ ≤ L + |α| := by
    have hx : |x i| ≤ L := by
      have hi : (i.val : ℝ) ≤ (m+1 : ℝ) := by exact_mod_cast i.isLt.le
      simp only [x, grid, zero_add, abs_mul, abs_of_pos hh, Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_left hi hh.le).trans hstep.le
    simp only [D, apply_ite norm, norm_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine (norm_add_le _ _).trans ?_
    simpa only [norm_real, Real.norm_eq_abs, norm_mul, norm_I, one_mul] using
      add_le_add_left hx |α|
  have head : ∑ j, ‖(diff m * A) 0 j‖ ≤ (L + |α|) + (m+1 : ℝ) * (2 * |β| * t) := by
    calc
      _ ≤ ∑ j, (‖D 0 j‖ + 2 * |β| * t) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [diff_head]
        change ‖D 0 j + (β : ℂ) * kernel t (x j + α) - β * kernel t (x 0 - x j)‖ ≤ _
        refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        simp only [norm_mul, norm_real, Real.norm_eq_abs]
        have b (z : ℝ) := mul_le_mul_of_nonneg_left (kernel_bound ht z) (abs_nonneg β)
        linarith only [b (x j + α), b (x 0 - x j)]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        simpa using add_le_add (diag 0) (le_refl (∑ _ : Fin (m+1), 2 * |β| * t))
  have tail (i : Fin m) : ∑ j, ‖(diff m * A) i.succ j‖ ≤
      2 * (L + |α|) + |β| * t^2 * L := by
    calc
      _ ≤ ∑ j, (‖D i.succ j‖ + ‖D i.castSucc j‖ + |β| * (t^2 * h)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have dx : (x i.succ - x j) - (x i.castSucc - x j) = h := by
          simp [x, grid]; ring
        have e : (diff m * A) i.succ j = D i.succ j - D i.castSucc j -
            (β : ℂ) * (kernel t (x i.succ - x j) - kernel t (x i.castSucc - x j)) := by
          rw [diff_tail]
          simp only [A, G, Matrix.of_apply, D, x]
          ring
        rw [e]
        refine (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg β)
        simpa only [dx, abs_of_pos hh] using
          kernel_lipschitz ht (x i.succ - x j) (x i.castSucc - x j)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        calc
          _ ≤ (L + |α|) + (L + |α|) + (m+1 : ℝ) * (|β| * (t^2 * h)) :=
            add_le_add (add_le_add (diag _) (diag _)) le_rfl
          _ = 2 * (L + |α|) + |β| * t^2 * (h * (m+1 : ℝ)) := by ring
          _ = _ := by rw [hstep]
  have hb := row_bound (diff m * A)
  rw [Matrix.det_mul, diff_det, one_mul, Fin.prod_univ_succ] at hb
  refine hb.trans (mul_le_mul head ?_ (by positivity) (by positivity))
  simpa using (Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg ((diff m * A) i.succ j))
    (fun i _ => tail i))

private lemma continuum (α β t : ℝ) (ht : 0 < t) (L : ℝ) (hL : 0 < L)
    (hsmall : 2 * (L + |α|) + |β| * t^2 * L < 1) :
    Tendsto (fun m : ℕ => (G (m+1) 0 (L / (m+1 : ℝ)) α β t).det) atTop (𝓝 0) := by
  let r := 2 * (L + |α|) + |β| * t^2 * L
  have hr : 0 ≤ r := by unfold r; positivity
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hr hsmall
  have hmp := tendsto_self_mul_const_pow_of_lt_one hr hsmall
  have hlim : Tendsto (fun m : ℕ =>
      ((L + |α|) + (m+1 : ℝ) * (2 * |β| * t)) * r^m) atTop (𝓝 0) := by
    have H := (hp.const_mul (L + |α| + 2 * |β| * t)).add (hmp.const_mul (2 * |β| * t))
    rw [mul_zero, mul_zero, add_zero] at H
    exact H.congr (fun m => by ring)
  exact squeeze_zero_norm (fun m => estimate m α β t L ht hL) hlim

end
end OMA.S_mo_39255_c2

open OMA.S_mo_39255_c2

theorem OMA.solution : type_of% @OMA.S_mo_39255_c2.main := by
  exact ⟨evaluate, fun α β t ht =>
    ⟨skew t, kernel_lipschitz ht, original α β t,
      fun m L => estimate m α β t L ht, continuum α β t ht⟩⟩
