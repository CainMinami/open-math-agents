import OMAStatements.S_mo_364769_c2

open Matrix

private lemma conj_trace {n : ℕ} (P B : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P) :
    (P⁻¹ * B * P).trace = B.trace := by
  rw [Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hP),
    Matrix.one_mul]

private lemma conj_det {n : ℕ} (P B : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P) :
    (P⁻¹ * B * P).det = B.det := by
  have h : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hP).ne_zero
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  field_simp

private lemma my_conj_pow {n : ℕ} (P B : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P) (m : ℕ) :
    (P⁻¹ * B * P) ^ m = P⁻¹ * B ^ m * P := by
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hP)
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hP)
  induction m with
  | zero => simp [h2]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc P⁻¹ * B ^ m * P * (P⁻¹ * B * P) = P⁻¹ * B ^ m * (P * P⁻¹) * B * P := by
          simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (B ^ m * B) * P := by rw [h1]; simp only [Matrix.mul_one, Matrix.mul_assoc]

private lemma nonneg_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (m : ℕ) : ∀ i j, 0 ≤ (A ^ m) i j := by
  induction m with
  | zero => intro i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)

private lemma part1 (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (h : OMA.S_mo_364769_c2.SimilarToNonneg B) (m : ℕ) : 0 ≤ (B ^ m).trace := by
  obtain ⟨P, hP, hA⟩ := h
  have := conj_trace P (B ^ m) hP
  rw [← this, ← my_conj_pow P B hP m]
  exact Finset.sum_nonneg fun i _ => nonneg_pow _ hA m i i

private lemma of_mul {P B A : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det ≠ 0)
    (hA : ∀ i j, 0 ≤ A i j) (h : B * P = P * A) : OMA.S_mo_364769_c2.SimilarToNonneg B := by
  refine ⟨P, (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hP), ?_⟩
  have : P⁻¹ * B * P = A := by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hP),
      Matrix.one_mul]
  rw [this]; exact hA

private lemma key (a b c d : ℝ) (ht : 0 ≤ a + d) (hD : 4 * (a * d - b * c) ≤ (a + d) ^ 2) :
    OMA.S_mo_364769_c2.SimilarToNonneg !![a, b; c, d] := by
  rcases em (c = 0) with hc | hc
  · subst hc
    rcases em (b = 0) with hb | hb
    · subst hb
      rcases em (0 ≤ a ∧ 0 ≤ d) with had | had
      · refine of_mul (P := 1) (A := !![a, 0; 0, d]) (by simp) ?_ (by simp)
        intro i j; fin_cases i <;> fin_cases j <;> simp [had.1, had.2]
      · have hne : d - a ≠ 0 := by
          intro h; apply had; constructor <;> nlinarith
        refine of_mul (P := !![1, a; 1, d]) (A := !![0, -(a * d); 1, a + d])
          (by simp [Matrix.det_fin_two]; intro h; apply hne; linarith) ?_ ?_
        · have hneg : a * d ≤ 0 := by
            rcases not_and_or.mp had with h | h <;> push Not at h <;> nlinarith
          intro i j; fin_cases i <;> fin_cases j <;> simp
          · linarith
          · linarith
        · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · rcases le_or_gt (a * d) 0 with hd | hd
      · refine of_mul (P := !![0, b; 1, d]) (A := !![0, -(a * d); 1, a + d])
          (by simp [Matrix.det_fin_two]; exact hb) ?_ ?_
        · intro i j; fin_cases i <;> fin_cases j <;> simp
          · linarith
          · linarith
        · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      · have ha : 0 < a := by nlinarith
        have hd' : 0 < d := by nlinarith
        rcases le_or_gt 0 b with hb0 | hb0
        · refine of_mul (P := 1) (A := !![a, b; 0, d]) (by simp) ?_ (by simp)
          intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
        · refine of_mul (P := !![1, 0; 0, -1]) (A := !![a, -b; 0, d]) (by simp [Matrix.det_fin_two]) ?_ ?_
          · intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
          · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rcases le_or_gt (a * d - b * c) 0 with hd | hd
    · refine of_mul (P := !![1, a; 0, c]) (A := !![0, -(a * d - b * c); 1, a + d])
        (by simp [Matrix.det_fin_two]; exact hc) ?_ ?_
      · intro i j; fin_cases i <;> fin_cases j <;> simp
        · linarith
        · linarith
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · set D := (a + d) ^ 2 - 4 * (a * d - b * c) with hDdef
      have hD0 : 0 ≤ D := by linarith
      set s := Real.sqrt D with hs
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hss : s * s = D := Real.mul_self_sqrt hD0
      have hst : s ≤ a + d := by nlinarith
      set l := (a + d + s) / 2 with hl
      refine of_mul (P := !![l - d, 1; c, 0]) (A := !![l, 1; 0, a + d - l])
        (by simp [Matrix.det_fin_two]; exact hc) ?_ ?_
      · intro i j; fin_cases i <;> fin_cases j <;> simp
        · rw [hl]; linarith
        · rw [hl]; linarith
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        · rw [hl]; nlinarith
        · ring

private lemma part2 (B : Matrix (Fin 2) (Fin 2) ℝ) :
    OMA.S_mo_364769_c2.SimilarToNonneg B ↔ 0 ≤ B.trace ∧ 4 * B.det ≤ B.trace ^ 2 := by
  constructor
  · rintro ⟨P, hP, hA⟩
    rw [← conj_trace P B hP, ← conj_det P B hP]
    set A := P⁻¹ * B * P
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    have h1 := hA 0 0; have h2 := hA 1 1; have h3 := hA 0 1; have h4 := hA 1 0
    constructor
    · linarith
    · nlinarith [sq_nonneg (A 0 0 - A 1 1), mul_nonneg h3 h4]
  · rintro ⟨ht, hD⟩
    rw [Matrix.eta_fin_two B]
    rw [Matrix.trace_fin_two] at ht hD
    rw [Matrix.det_fin_two] at hD
    exact key _ _ _ _ ht hD

private lemma part3 : OMA.S_mo_364769_c2.SimilarToNonneg !![(1 : ℝ), 1; 0, 1] ∧
      ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P ∧
        (P⁻¹ * !![(1 : ℝ), 1; 0, 1] * P).IsSymm := by
  refine ⟨⟨1, isUnit_one, ?_⟩, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨P, hP, hS⟩
    set B : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 0, 1] with hBdef
    have ht := conj_trace P B hP
    have hd := conj_det P B hP
    set A := P⁻¹ * B * P with hAdef
    have hsym : A 1 0 = A 0 1 := by
      have := congrFun (congrFun hS 0) 1
      simpa [Matrix.transpose_apply] using this
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at ht
    rw [Matrix.det_fin_two, Matrix.det_fin_two] at hd
    simp [hBdef] at ht hd
    have h01 : A 0 1 = 0 := by nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1)]
    have h00 : A 0 0 = 1 := by nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1)]
    have h11 : A 1 1 = 1 := by linarith
    have hA1 : A = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, hsym]
    have hdet : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hP).ne_zero
    have hB1 : B = 1 := by
      have e : P * A * P⁻¹ = B := by
        rw [hAdef]
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mul, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.mul_one]
      rw [← e, hA1, Matrix.mul_one, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)]
    have := congrFun (congrFun hB1 0) 1
    simp [hBdef] at this

theorem OMA.solution : type_of% @OMA.S_mo_364769_c2.main :=
  ⟨part1, part2, part3⟩
