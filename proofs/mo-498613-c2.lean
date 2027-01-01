import OMAStatements.S_mo_498613_c2

open OMA.S_mo_498613_c2
open Real (sqrt)

variable {n : ℕ}

private lemma scaleZ {K : Type} [RCLike K] (A : Matrix (Fin n) (Fin n) K) (c : K) :
    Z (c • A) = sqrt ‖c‖ * Z A := by
  simp only [Z, Matrix.smul_apply, smul_eq_mul, norm_mul, Real.sqrt_mul (norm_nonneg _),
    Finset.mul_sum]

private lemma byCols {A : Matrix (Fin n) (Fin n) ℝ} (h : Stochastic A) :
    Z A = ∑ j, ∑ i, sqrt (A i j) := by
  unfold Z
  rw [Finset.sum_comm]
  simp only [Real.norm_eq_abs, abs_of_nonneg (h.1 _ _)]

private lemma uniformZ [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hu : ∀ i j, A i j = (n : ℝ)⁻¹) : Z A = n * sqrt n := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hs : 0 < sqrt n := by positivity
  have he : (n : ℝ) * (sqrt n)⁻¹ = sqrt n := by
    rw [← div_eq_mul_inv, div_eq_iff hs.ne', ← sq, Real.sq_sqrt hn.le]
  simp [Z, hu, Real.sqrt_inv, he]

private lemma deviation {A : Matrix (Fin n) (Fin n) ℝ} (h : Stochastic A) :
    (∑ j, ∑ i, (sqrt n * sqrt (A i j) - 1)^2) =
      2 * sqrt n * (n * sqrt n - Z A) := by
  have col (j : Fin n) : (∑ i, (sqrt n * sqrt (A i j) - 1)^2) =
      2 * n - 2 * sqrt n * ∑ i, sqrt (A i j) := by
    have e (i : Fin n) : (sqrt n * sqrt (A i j) - 1)^2 =
        (n : ℝ) * A i j + 1 - 2 * sqrt n * sqrt (A i j) := by
      rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (h.1 i j)]
      ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      h.2 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [col, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, byCols h]
  linear_combination -2 * (n : ℝ) * Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)

private lemma rowBound (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ k, |B i k| ≤ Z B ^ 2 := by
  let r := fun j => ∑ k, sqrt |B j k|
  have hr (j : Fin n) : 0 ≤ r j := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hi : r i ≤ Z B := by
    simp only [Z, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := r) (fun j _ => hr j) (Finset.mem_univ i)
  calc
    _ ≤ ∑ k, sqrt |B i k| * r i := by
      apply Finset.sum_le_sum
      intro k _
      have ht : sqrt |B i k| ≤ r i :=
        Finset.single_le_sum (f := fun j => sqrt |B i j|) (fun j _ => Real.sqrt_nonneg _)
          (Finset.mem_univ k)
      exact (Real.mul_self_sqrt (abs_nonneg _)).symm.le.trans
        (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _))
    _ = r i * r i := by rw [← Finset.sum_mul]
    _ ≤ Z B ^ 2 := by rw [sq]; exact mul_self_le_mul_self (hr i) hi

private lemma diffBound {A : Matrix (Fin n) (Fin n) ℝ} (h : Stochastic A)
    {d : ℝ} (hd : ∀ i j, |sqrt n * sqrt (A i j) - 1| ≤ d) (k i j : Fin n) :
    |sqrt n * (A k i - A k j)| ≤ 4 * d := by
  have ht (l : Fin n) : sqrt (A k l) ≤ 1 := by
    rw [Real.sqrt_le_one, ← h.2 l]
    exact Finset.single_le_sum (f := fun a => A a l) (fun a _ => h.1 a l) (Finset.mem_univ k)
  have eq : sqrt n * (A k i - A k j) =
      ((sqrt n * sqrt (A k i) - 1) - (sqrt n * sqrt (A k j) - 1)) *
      (sqrt (A k i) + sqrt (A k j)) := by
    linear_combination sqrt n * Real.sq_sqrt (h.1 k j) - sqrt n * Real.sq_sqrt (h.1 k i)
  rw [eq, abs_mul, abs_of_nonneg (show 0 ≤ sqrt (A k i) + sqrt (A k j) by positivity)]
  calc
    _ ≤ (d + d) * (1 + 1) := mul_le_mul
      ((abs_sub _ _).trans (add_le_add (hd k i) (hd k j))) (add_le_add (ht i) (ht j))
      (by positivity) (add_nonneg ((abs_nonneg _).trans (hd k i)) ((abs_nonneg _).trans (hd k j)))
    _ = _ := by ring

private lemma inverseBound {A : Matrix (Fin n) (Fin n) ℝ} (h : Stochastic A)
    (hn : 2 ≤ n) (ha : IsUnit A.det) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : ∀ i j, |sqrt n * sqrt (A i j) - 1| ≤ d) :
    sqrt n ≤ 4 * d * Z A⁻¹ ^ 2 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have e : (∑ k, sqrt n * (A k i - A k j) * A⁻¹ i k) = sqrt n := by
    calc
      _ = sqrt n * ((A⁻¹ * A) i i - (A⁻¹ * A) i j) := by
        rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by simp [Matrix.nonsing_inv_mul A ha, hij]
  calc
    _ = |∑ k, sqrt n * (A k i - A k j) * A⁻¹ i k| := by
      rw [e, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ ∑ k, |sqrt n * (A k i - A k j) * A⁻¹ i k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, 4 * d * |A⁻¹ i k| := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (diffBound h hd k i j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (rowBound _ _) (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_498613_c2.main := by
  constructor
  · intro K inst m A
    constructor
    · unfold entryLp Z
      rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, Real.rpow_two]
      simp only [Real.sqrt_eq_rpow]
    intro c hc ha
    have hi : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hc, Matrix.nonsing_inv_mul A ha]
    exact ⟨scaleZ A c, by rw [hi, scaleZ, norm_inv, Real.sqrt_inv]⟩
  intro m inst
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hs : 0 < sqrt m := Real.sqrt_pos.mpr hm
  constructor
  · let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ => (m : ℝ)⁻¹
    refine ⟨U, ⟨fun _ _ => inv_nonneg.mpr hm.le, ?_⟩, uniformZ (fun _ _ => rfl)⟩
    intro j
    simp [U, hm.ne']
  intro A h
  constructor
  · rw [byCols h]
    apply Finset.sum_congr rfl
    intro j _
    have hp : 0 < ∑ i, sqrt (A i j) := by
      obtain ⟨i, hi, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        ((h.2 j).trans_ne one_ne_zero)
      exact Finset.sum_pos' (fun _ _ => Real.sqrt_nonneg _)
        ⟨i, hi, Real.sqrt_pos.mpr (lt_of_le_of_ne (h.1 i j) (Ne.symm hp))⟩
    unfold renyiHalf
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log hp]
  let D := 2 * sqrt m * (m * sqrt m - Z A)
  have hD : 0 ≤ D := by
    unfold D
    rw [← deviation h]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd (i j : Fin m) : |sqrt m * sqrt (A i j) - 1| ≤ sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    unfold D
    rw [← deviation h]
    refine le_trans ?_ (Finset.single_le_sum (f := fun l =>
      ∑ k, (sqrt m * sqrt (A k l) - 1)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun k => (sqrt m * sqrt (A k j) - 1)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hD (by positivity : 0 < 2 * sqrt m)), ?_, ?_⟩
  · refine ⟨?_, uniformZ⟩
    intro he i j
    have hz := hd i j
    simp only [D, he, sub_self, mul_zero, Real.sqrt_zero, abs_nonpos_iff, sub_eq_zero] at hz
    have ht : (sqrt m * sqrt (A i j)) ^ 2 = (1 : ℝ) ^ 2 := congrArg (fun x : ℝ => x ^ 2) hz
    rw [mul_pow, Real.sq_sqrt hm.le, Real.sq_sqrt (h.1 i j), one_pow] at ht
    exact mul_left_cancel₀ hm.ne' (ht.trans (mul_inv_cancel₀ hm.ne').symm)
  · intro hn ha
    have hb := inverseBound h hn ha (Real.sqrt_nonneg D) hd
    apply le_of_mul_le_mul_left _ hs
    calc
      _ ≤ (4 * sqrt D * Z A⁻¹ ^ 2) * (4 * sqrt D * Z A⁻¹ ^ 2) :=
        mul_self_le_mul_self hs.le hb
      _ = 16 * (sqrt D)^2 * Z A⁻¹ ^ 4 := by ring
      _ = _ := by rw [Real.sq_sqrt hD]; unfold D; ring
