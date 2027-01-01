import OMAStatements.S_mo_44926_c2

open scoped Matrix ComplexConjugate

private def rows (w : ℂ) : Matrix (Fin 6) (Fin 8) ℂ :=
  !![1, 1, 1, 1, w, 1, 1, 1;
     1, w^2, w^3, 1, 1, -1, -1, -w^2;
     1, -w, w^2, -1, w, w, -w^2, -1;
     1, -1, -w^3, -w^2, -1, w^2, -1, 1;
     1, -w^2, w^2, w^3, -w, -w^2, w^2, -w^3;
     1, w^3, -1, -w^3, -w, -w^3, 1, w^3]

private lemma unitProd {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

private lemma gram (w : ℂ) (hw : w^4 = -1) (hc : conj w = -w^3) :
    rows w * (rows w)ᴴ = (8 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  have h2 : conj (w^2) = -w^2 := by
    rw [map_pow, hc]; linear_combination w^2 * hw
  have h3 : conj (w^3) = -w := by
    rw [map_pow, hc]; linear_combination (w - w^5) * hw
  have h5 : w^5 = -w := by linear_combination w * hw
  have h6 : w^6 = -w^2 := by linear_combination w^2 * hw
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, rows,
      h2, h3, hc, -map_pow] <;>
    ring_nf <;> simp [hw, h5, h6] <;> ring

private lemma crossZero {a b c t : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (ht : t * conj t = 2) (e : t * (a - b) = 2 * c) :
    a * conj b + b * conj a = 0 := by
  have h := congrArg (fun z : ℂ => z * conj z) e
  rw [map_mul, map_sub, map_mul, map_ofNat, mul_mul_mul_comm t,
    ht, mul_mul_mul_comm (2 : ℂ) c, unitProd hc] at h
  linear_combination unitProd ha + unitProd hb - h / 2

private lemma blocked (w : ℂ) (hw : w^4 = -1) (hc : conj w = -w^3)
    (hn : ‖w‖ = 1) (y : Fin 8 → ℂ) (hy : ∀ j, ‖y j‖ = 1)
    (h : (rows w).mulVec y = 0) : False := by
  have h4 : w^4 + 1 = 0 := by rw [hw]; ring
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, rows] at e0 e1 e2 e3 e4 e5
  -- Eliminate all but coordinates 0, 1, 3, 4 modulo w^4 + 1.
  have E : 16 * y 1 - 8 * (w - w^3) * (y 0 - y 4) = 0 := by
    linear_combination (w^3 - w^2 - w + 3) * e0 + (-2 * w^2) * e1 +
        (3 * w^3 - w^2 - w + 1) * e2 + (2 * w^3 - 2 * w - 2) * e3 +
        (w^3 + 3 * w^2 - w - 1) * e4 + (w^3 + w^2 - 3 * w - 1) * e5 -
        ((w^2 - 11) * y 1 + (-2 * w^2 + 2 * w + 4) * y 2 +
        (2) * y 3 + (2) * y 4 +
        (3 - w^2) * y 5 + (4 - 2 * w) * y 6 +
        (-2 * w) * y 7) * h4
  have D : 16 * y 3 + 8 * (1 + w^2) * (y 0 - w^2 * y 4) = 0 := by
    linear_combination (-w^3 + w^2 - w + 3) * e0 + (4) * e1 +
        (-w^3 + w^2 - w - 1) * e2 + (4 * w^2) * e3 +
        (w^3 + w^2 - w + 1) * e4 + (w^3 + w^2 + 3 * w + 1) * e5 -
        ((w^2 + 3) * y 1 + (2 - 4 * w) * y 2 +
        (-8) * y 3 + (-4) * y 4 +
        (-w^2 - 2 * w - 1) * y 5 + (2 * w) * y 6 +
        (4) * y 7) * h4 - 8 * y 4 * h4
  have h2 : conj (w^2) = -w^2 := by
    rw [map_pow, hc]; linear_combination w^2 * hw
  have h3 : conj (w^3) = -w := by
    rw [map_pow, hc]; linear_combination (w - w^5) * hw
  -- The two modulus constraints kill both parts of the same cross product.
  have A := crossZero (t := w - w^3) (hy 0) (hy 4) (hy 1)
    (by rw [map_sub, hc, h3]; linear_combination (w^2 - 2) * h4)
    (by linear_combination -E / 8)
  have B := crossZero (t := 1 + w^2) (b := w^2 * y 4) (c := -y 3) (hy 0)
    (by simp [hn, hy]) (by simp [hy])
    (by rw [map_add, map_one, h2]; linear_combination -h4)
    (by linear_combination D / 8)
  rw [map_mul, h2] at B
  have Z : w^2 * y 4 * conj (y 0) = 0 := by
    linear_combination (w^2 * A + B) / 2
  have H := congrArg norm Z
  simp [hn, hy] at H

theorem OMA.solution : type_of% @OMA.S_mo_44926_c2.main := by
  constructor
  · intro n d F hd hu hg
    let i : Fin d := ⟨0, hd⟩
    have h := congrArg (fun M => M i i) hg
    simp [Matrix.mul_apply, fun j => unitProd (hu i j)] at h
    exact_mod_cast h.symm
  · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n := 4) (by decide)
    have hn : ‖w‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (n := 4) (by decide)).mp
      rw [← norm_pow, hw, norm_neg, norm_one, one_pow]
    have hc : conj w = -w^3 := by
      apply mul_left_cancel₀ (show w ≠ 0 by intro he; simp [he] at hn)
      rw [unitProd hn]
      linear_combination hw
    refine ⟨8, 6, rows w, by decide, by decide, by decide, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [rows, hn]
    · simpa using gram w hw hc
    · rintro ⟨x, hx, he⟩
      exact blocked w hw hc hn (star x) (by intro j; simp [hx]) he
