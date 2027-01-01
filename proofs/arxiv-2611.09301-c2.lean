import OMAStatements.S_arxiv_2611_09301_c2

namespace OMA_P_2611_09301_c2

open scoped BigOperators Matrix
open OMA.S_arxiv_2611_09301_c2

private lemma eval_charpoly_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    M.charpoly.eval t = (t • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det := by
  change (Polynomial.evalRingHom t) M.charmatrix.det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;>
    simp [h, Matrix.charmatrix, Matrix.one_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.diagonal_apply]

/-! ### Helper: General tridiagonal continuant determinant recurrence -/

/-- General `k × k` tridiagonal matrix in reverse order: row `0` holds `d (k - 1)`. -/
private def triMat (d sup sub : ℕ → ℂ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j =>
    if i.val = j.val then d (k - 1 - i.val)
    else if i.val + 1 = j.val then sup (k - 1 - j.val)
    else if j.val + 1 = i.val then sub (k - 1 - i.val)
    else 0

private lemma triMat_det_zero (d sup sub : ℕ → ℂ) : (triMat d sup sub 0).det = 1 := by
  simp [Matrix.det_isEmpty]

private lemma triMat_det_one (d sup sub : ℕ → ℂ) : (triMat d sup sub 1).det = d 0 := by
  simp [Matrix.det_unique, triMat]

private lemma triMat_det_succ_succ (d sup sub : ℕ → ℂ) (k : ℕ) :
    (triMat d sup sub (k + 2)).det =
      d (k + 1) * (triMat d sup sub (k + 1)).det -
        sup k * sub k * (triMat d sup sub k).det := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_add (0 : Fin (k + 2)) (1 : Fin (k + 2)) (Fin.ne_of_val_ne (by simp))]
  · have h00 : triMat d sup sub (k + 2) 0 0 = d (k + 1) := by
      simp [triMat]
    have h01 : triMat d sup sub (k + 2) 0 1 = sup k := by
      simp [triMat]
    have hsub0 : (triMat d sup sub (k + 2)).submatrix Fin.succ (Fin.succAbove 0) =
        triMat d sup sub (k + 1) := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, triMat, Fin.val_succ]
      have hi := i.isLt; have hj := j.isLt
      split_ifs <;> first | rfl | (congr 1; omega) | omega
    have hsub1 : ((triMat d sup sub (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).det =
        sub k * (triMat d sup sub k).det := by
      rw [Matrix.det_succ_column_zero]
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · have h10 : ((triMat d sup sub (k + 2)).submatrix Fin.succ (Fin.succAbove 1)) 0 0 =
            sub k := by
          have hc0 : (1 : Fin (k + 2)).succAbove 0 = 0 := by
            apply Fin.ext; simp [Fin.succAbove]
          simp only [Matrix.submatrix_apply, hc0, Fin.succ_zero_eq_one, triMat,
            Fin.val_one, Fin.val_zero]
          norm_num
        have hsub10 :
            (((triMat d sup sub (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
              (Fin.succAbove 0) Fin.succ) = triMat d sup sub k := by
          ext i j
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero, triMat, Fin.val_succ]
          have h1 : ((1 : Fin (k + 2)).succAbove j.succ).val = j.val + 2 := by
            simp only [Fin.succAbove, Fin.lt_iff_val_lt_val, Fin.val_castSucc, Fin.val_succ,
              Fin.val_one]
            rw [if_neg (by omega)]; simp
          rw [h1]
          have hi := i.isLt; have hj := j.isLt
          split_ifs <;> first | rfl | (congr 1; omega) | omega
        rw [h10, hsub10]; simp
      · intro i _ hi
        have hival : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
        have hzero : ((triMat d sup sub (k + 2)).submatrix Fin.succ (Fin.succAbove 1)) i 0 = 0 := by
          have hc0 : (1 : Fin (k + 2)).succAbove 0 = 0 := by
            apply Fin.ext; simp [Fin.succAbove]
          simp only [Matrix.submatrix_apply, hc0, triMat, Fin.val_succ, Fin.val_zero]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [hzero]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, h00, h01, hsub0, hsub1]
    ring
  · intro j _ ⟨hj0, hj1⟩
    have h0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
    have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext (by
      rw [h, Fin.val_one']; exact (Nat.mod_eq_of_lt (by omega : 1 < k + 2)).symm))
    have hj2 : 2 ≤ j.val := by omega
    have hzero : triMat d sup sub (k + 2) 0 j = 0 := by
      unfold triMat
      have ha : (0 : Fin (k + 2)).val ≠ j.val := by change 0 ≠ j.val; omega
      have hb : (0 : Fin (k + 2)).val + 1 ≠ j.val := by change 1 ≠ j.val; omega
      have hc : j.val + 1 ≠ (0 : Fin (k + 2)).val := by change j.val + 1 ≠ 0; omega
      rw [if_neg ha, if_neg hb, if_neg hc]
    simp [hzero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma energyBlockGen_eq_triMat (V : ℝ → ℂ) (N : ℕ) (cMinus cPlus E : ℂ) (k : ℕ) :
    energyBlockGen V N cMinus cPlus E k =
      triMat (fun j => E - V ((j : ℝ) / (N : ℝ))) (fun _ => -cPlus) (fun _ => -cMinus) k := by
  ext i j
  simp [energyBlockGen, triMat]

private lemma energyBlock_eq_energyBlockGen (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    energyBlock V N α E k = energyBlockGen V N (α : ℂ) (α : ℂ) E k := by
  ext i j
  simp only [energyBlock, energyBlockGen]
  split_ifs <;> first | rfl | omega

private lemma energyBlock_det_zero (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) :
    (energyBlock V N α E 0).det = 1 := by
  rw [energyBlock_eq_energyBlockGen, energyBlockGen_eq_triMat, triMat_det_zero]

private lemma energyBlock_det_one (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) :
    (energyBlock V N α E 1).det = E - V 0 := by
  rw [energyBlock_eq_energyBlockGen, energyBlockGen_eq_triMat, triMat_det_one]
  simp

private lemma energyBlock_det_rec (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    (energyBlock V N α E (k + 2)).det =
      (E - V ((k + 1 : ℕ) / (N : ℝ))) * (energyBlock V N α E (k + 1)).det -
        (α : ℂ) ^ 2 * (energyBlock V N α E k).det := by
  simp only [energyBlock_eq_energyBlockGen, energyBlockGen_eq_triMat, triMat_det_succ_succ]
  push_cast; ring

/-! ### Part 1: Parent eq. (4.1) verbatim -/

private lemma part1 (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ)
    (_hN : 0 < N) (_hα : 0 < α) (_hV : ContinuousOn V (Set.Icc 0 1)) :
    (energyBlock V N α E 0).det = 1 ∧
    (1 ≤ N → (energyBlock V N α E 1).det = E - V 0) ∧
    ∀ k : ℕ, k + 2 ≤ N →
      (energyBlock V N α E (k + 2)).det =
        (E - V ((k + 1 : ℕ) / (N : ℝ))) * (energyBlock V N α E (k + 1)).det -
          (α : ℂ) ^ 2 * (energyBlock V N α E k).det :=
  ⟨energyBlock_det_zero V N α E,
   fun _ => energyBlock_det_one V N α E,
   fun k _ => energyBlock_det_rec V N α E k⟩

/-! ### Part 2: Transfer matrices, general off-diagonals, rotation, non-normality -/

private lemma part2_transfer (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    transferProd V N α E k 0 0 = (energyBlock V N α E k).det ∧
    (transferProd V N α E k).det = (α : ℂ) ^ (2 * k) := by
  have hcol : ∀ m : ℕ,
      transferProd V N α E (m + 1) 0 0 = (energyBlock V N α E (m + 1)).det ∧
      transferProd V N α E (m + 1) 1 0 = (energyBlock V N α E m).det := by
    intro m
    induction m with
    | zero =>
      rw [transferProd, transferProd, Matrix.mul_one, energyBlock_det_one, energyBlock_det_zero]
      simp [transferStep]
    | succ m ih =>
      constructor
      · rw [transferProd, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [transferStep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [ih.1, ih.2, energyBlock_det_rec]
        push_cast; ring
      · rw [transferProd, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [transferStep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          one_mul, zero_mul, add_zero]
        exact ih.1
  have h0 : transferProd V N α E k 0 0 = (energyBlock V N α E k).det := by
    cases k with
    | zero => simp [transferProd, energyBlock_det_zero]
    | succ m => exact (hcol m).1
  have hdet : (transferProd V N α E k).det = (α : ℂ) ^ (2 * k) := by
    clear h0
    induction k with
    | zero => simp [transferProd]
    | succ k ih =>
      rw [transferProd, Matrix.det_mul, ih]
      have hs : (transferStep V N α E k).det = (α : ℂ) ^ 2 := by
        rw [Matrix.det_fin_two]; simp [transferStep]
      rw [hs, show 2 * (k + 1) = 2 + 2 * k by ring, pow_add]
  exact ⟨h0, hdet⟩

private lemma part2_gen_offdiag (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (cMinus cPlus E : ℂ) (k : ℕ)
    (hprod : cMinus * cPlus = (α : ℂ) ^ 2) :
    (energyBlockGen V N cMinus cPlus E k).det = (energyBlock V N α E k).det := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rw [energyBlockGen_eq_triMat, triMat_det_zero, energyBlock_det_zero]
    | 1 => rw [energyBlockGen_eq_triMat, triMat_det_one, energyBlock_det_one]; simp
    | k + 2 =>
      rw [energyBlockGen_eq_triMat, triMat_det_succ_succ,
        ← energyBlockGen_eq_triMat, ← energyBlockGen_eq_triMat,
        ih (k + 1) (by omega), ih k (by omega), energyBlock_det_rec]
      push_cast
      have : (-cPlus) * (-cMinus) = (α : ℂ) ^ 2 := by rw [neg_mul_neg, mul_comm, hprod]
      rw [this]

private lemma part2_rotation (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) :
    ((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - schrMat V N (α : ℂ)).det =
      (-Complex.I) ^ N *
        (((Complex.I * E) • (1 : Matrix (Fin N) (Fin N) ℂ) -
          schrMat (fun x => Complex.I * V x) N (Complex.I * (α : ℂ))).det) := by
  have hmat : ((E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - schrMat V N (α : ℂ)) =
      (-Complex.I) •
        (((Complex.I * E) • (1 : Matrix (Fin N) (Fin N) ℂ) -
          schrMat (fun x => Complex.I * V x) N (Complex.I * (α : ℂ)))) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, schrMat, smul_eq_mul]
    split_ifs <;> (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring)
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

private lemma part2_normality (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (hα : 0 < α) :
    let reH : Matrix (Fin N) (Fin N) ℂ :=
      fun i j => if i.val = j.val then ((V ((i.val : ℝ) / (N : ℝ))).re : ℂ)
                 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then (α : ℂ) else 0
    let imD : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.diagonal fun i => ((V ((i.val : ℝ) / (N : ℝ))).im : ℂ)
    (reH * imD = imD * reH ↔
      ∀ k : ℕ, k + 1 < N →
        (V ((k : ℝ) / (N : ℝ))).im = (V (((k + 1 : ℕ) : ℝ) / (N : ℝ))).im) := by
  intro reH imD
  constructor
  · intro hcomm k hk
    have hent := congrFun (congrFun hcomm ⟨k, by omega⟩) ⟨k + 1, hk⟩
    simp only [imD, Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
    dsimp only [reH] at hent
    have hne : k ≠ k + 1 := by omega
    rw [if_neg hne, if_pos (Or.inl rfl)] at hent
    have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    rw [mul_comm _ (α : ℂ)] at hent
    have heq := mul_left_cancel₀ hα0 hent
    exact (Complex.ofReal_injective heq).symm
  · intro hadj
    ext i j
    simp only [imD, Matrix.mul_diagonal, Matrix.diagonal_mul]
    dsimp only [reH]
    by_cases h0 : i.val = j.val
    · have hij : i = j := Fin.ext h0
      subst hij; ring
    · by_cases h1 : i.val + 1 = j.val
      · rw [if_neg h0, if_pos (Or.inl h1)]
        have := hadj i.val (by have := j.isLt; omega)
        rw [show ((i.val + 1 : ℕ) : ℝ) = (j.val : ℝ) by exact_mod_cast h1] at this
        rw [this]; ring
      · by_cases h2 : j.val + 1 = i.val
        · rw [if_neg h0, if_pos (Or.inr h2)]
          have := hadj j.val (by have := i.isLt; omega)
          rw [show ((j.val + 1 : ℕ) : ℝ) = (i.val : ℝ) by exact_mod_cast h2] at this
          rw [this]; ring
        · rw [if_neg h0, if_neg (not_or.mpr ⟨h1, h2⟩), zero_mul, mul_zero]

/-! ### Part 3: Frozen roots eq. (4.2) -/

private lemma part3 (α : ℝ) (E v p : ℂ) (hα : 0 < α) :
    let ρp := (α : ℂ) * Complex.exp (Complex.I * p)
    let ρm := (α : ℂ) * Complex.exp (-Complex.I * p)
    ρp * ρm = (α : ℂ) ^ 2 ∧
    ‖ρp‖ = α * Real.exp (-p.im) ∧
    ‖ρm‖ = α * Real.exp p.im ∧
    ((∀ ρ : ℂ, ρ ^ 2 - (E - v) * ρ + (α : ℂ) ^ 2 = (ρ - ρp) * (ρ - ρm)) ↔
      E - v = 2 * (α : ℂ) * Complex.cos p) ∧
    (E - v = 2 * (α : ℂ) * Complex.cos p →
      (ρp = ρm ↔ v = E - 2 * (α : ℂ) ∨ v = E + 2 * (α : ℂ))) ∧
    (0 < p.re → p.re < Real.pi →
      (p.im < 0 ↔ ‖ρm‖ < ‖ρp‖) ∧
      (p.im = 0 ↔ ‖ρp‖ = ‖ρm‖) ∧
      (0 < p.im ↔ ‖ρp‖ < ‖ρm‖)) := by
  intro ρp ρm
  have hprod : ρp * ρm = (α : ℂ) ^ 2 := by
    dsimp only [ρp, ρm]
    calc (α : ℂ) * Complex.exp (Complex.I * p) * ((α : ℂ) * Complex.exp (-Complex.I * p))
        = (α : ℂ) ^ 2 * (Complex.exp (Complex.I * p) * Complex.exp (-Complex.I * p)) := by ring
      _ = (α : ℂ) ^ 2 * Complex.exp (Complex.I * p + -Complex.I * p) := by rw [← Complex.exp_add]
      _ = (α : ℂ) ^ 2 := by simp
  have hsum : ρp + ρm = 2 * (α : ℂ) * Complex.cos p := by
    dsimp only [ρp, ρm]
    rw [Complex.cos, show p * Complex.I = Complex.I * p by ring,
      show -p * Complex.I = -Complex.I * p by ring]
    ring
  have hnp : ‖ρp‖ = α * Real.exp (-p.im) := by
    dsimp only [ρp]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le, Complex.norm_exp]
    simp
  have hnm : ‖ρm‖ = α * Real.exp p.im := by
    dsimp only [ρm]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le, Complex.norm_exp]
    simp
  have hfac : (∀ ρ : ℂ, ρ ^ 2 - (E - v) * ρ + (α : ℂ) ^ 2 = (ρ - ρp) * (ρ - ρm)) ↔
      E - v = 2 * (α : ℂ) * Complex.cos p := by
    constructor
    · intro h
      have h1 := h 1
      have h2 : (1 - ρp) * (1 - ρm) = 1 - (ρp + ρm) + ρp * ρm := by ring
      rw [h2, hprod, hsum] at h1
      linear_combination -h1
    · intro h ρ
      calc ρ ^ 2 - (E - v) * ρ + (α : ℂ) ^ 2
          = ρ ^ 2 - (ρp + ρm) * ρ + ρp * ρm := by rw [h, hsum, hprod]
        _ = (ρ - ρp) * (ρ - ρm) := by ring
  have hcoinc : E - v = 2 * (α : ℂ) * Complex.cos p →
      (ρp = ρm ↔ v = E - 2 * (α : ℂ) ∨ v = E + 2 * (α : ℂ)) := by
    intro h
    have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hsq : (ρp - ρm) ^ 2 = (E - v) ^ 2 - 4 * (α : ℂ) ^ 2 := by
      calc (ρp - ρm) ^ 2 = (ρp + ρm) ^ 2 - 4 * (ρp * ρm) := by ring
        _ = (E - v) ^ 2 - 4 * (α : ℂ) ^ 2 := by rw [hsum, ← h, hprod]
    rw [← sub_eq_zero, ← sq_eq_zero_iff (a := ρp - ρm), hsq]
    have hfac2 : (E - v) ^ 2 - 4 * (α : ℂ) ^ 2 =
        (E - v - 2 * (α : ℂ)) * (E - v + 2 * (α : ℂ)) := by ring
    rw [hfac2, mul_eq_zero]
    constructor
    · rintro (h1 | h2)
      · left; linear_combination -h1
      · right; linear_combination -h2
    · rintro (h1 | h2)
      · left; linear_combination -h1
      · right; linear_combination -h2
  refine ⟨hprod, hnp, hnm, hfac, hcoinc, fun _ _ => ?_⟩
  rw [hnp, hnm]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_lt_mul_iff_right₀ hα, Real.exp_lt_exp]; constructor <;> intro <;> linarith
  · rw [mul_right_inj' hα.ne', Real.exp_eq_exp]; constructor <;> intro <;> linarith
  · rw [mul_lt_mul_iff_right₀ hα, Real.exp_lt_exp]; constructor <;> intro <;> linarith

/-! ### Part 4: Frozen Dirichlet eigenvalues and eigenvectors -/

private lemma part4 (N : ℕ) (v α : ℂ) (j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    let u : Fin N → ℂ := fun k =>
      (Real.sin ((((k.val + 1) * j : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) : ℂ)
    let lam : ℂ := v + 2 * α * (Real.cos ((j : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) : ℂ)
    u ≠ 0 ∧ Matrix.mulVec (schrMat (fun _ => v) N α) u = lam • u := by
  intro u lam
  let θ : ℝ := (j : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt : θ < Real.pi := by
    dsimp only [θ]
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hN1]
    have hj_lt : (j : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j < N + 1)
    nlinarith [Real.pi_pos]
  have hne : u ≠ 0 := by
    intro h0
    have hk := congrFun h0 ⟨0, by omega⟩
    dsimp only [u, Pi.zero_apply] at hk
    have hr : Real.sin θ = 0 := by
      have : (((0 + 1) * j : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ) = θ := by
        dsimp only [θ]; simp
      rw [← this]; exact Complex.ofReal_eq_zero.mp hk
    exact (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne' hr
  refine ⟨hne, ?_⟩
  ext k
  have hsin_eq : ∀ m : ℕ,
      (((m * j : ℕ) : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) = (m : ℝ) * θ := fun m => by
    dsimp only [θ]; push_cast; ring
  have htrig : Real.sin ((k.val : ℝ) * θ) + Real.sin (((k.val + 2 : ℕ) : ℝ) * θ) =
      2 * Real.cos θ * Real.sin (((k.val + 1 : ℕ) : ℝ) * θ) := by
    have h1 : (k.val : ℝ) * θ = ((k.val + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    have h2 : ((k.val + 2 : ℕ) : ℝ) * θ = ((k.val + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]; ring
  have hsum_nb : ∑ l : Fin N, (if k.val + 1 = l.val ∨ l.val + 1 = k.val then u l else 0) =
      (Real.sin ((k.val : ℝ) * θ) + Real.sin (((k.val + 2 : ℕ) : ℝ) * θ) : ℝ) := by
    have hleft : (if h : 0 < k.val then u ⟨k.val - 1, by omega⟩ else 0) =
        (Real.sin ((k.val : ℝ) * θ) : ℂ) := by
      split_ifs with h
      · dsimp only [u]; rw [show k.val - 1 + 1 = k.val by omega, hsin_eq]
      · have hk0 : k.val = 0 := by omega
        simp [hk0]
    have hright : (if h : k.val + 1 < N then u ⟨k.val + 1, h⟩ else 0) =
        (Real.sin (((k.val + 2 : ℕ) : ℝ) * θ) : ℂ) := by
      split_ifs with h
      · dsimp only [u]; rw [hsin_eq]
      · have hkN : k.val + 2 = N + 1 := by omega
        have : ((k.val + 2 : ℕ) : ℝ) * θ = (j : ℝ) * Real.pi := by
          rw [hkN]; dsimp only [θ]; field_simp
        rw [this, Real.sin_nat_mul_pi]; simp
    have hsplit : ∑ l : Fin N, (if k.val + 1 = l.val ∨ l.val + 1 = k.val then u l else 0) =
        (if h : 0 < k.val then u ⟨k.val - 1, by omega⟩ else 0) +
        (if h : k.val + 1 < N then u ⟨k.val + 1, h⟩ else 0) := by
      have hsub : (Finset.univ.filter fun l : Fin N => k.val + 1 = l.val ∨ l.val + 1 = k.val) =
          (if h : 0 < k.val then {⟨k.val - 1, by omega⟩} else ∅) ∪
          (if h : k.val + 1 < N then {⟨k.val + 1, h⟩} else ∅) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hl : 0 < k.val <;> by_cases hr : k.val + 1 < N
        · simp only [dif_pos hl, dif_pos hr, Finset.mem_singleton, Fin.ext_iff]; omega
        · simp only [dif_pos hl, dif_neg hr, Finset.mem_singleton, Finset.notMem_empty,
            or_false, Fin.ext_iff]; omega
        · simp only [dif_neg hl, dif_pos hr, Finset.mem_singleton, Finset.notMem_empty,
            false_or, Fin.ext_iff]; omega
        · simp only [dif_neg hl, dif_neg hr, Finset.notMem_empty, or_self, iff_false]; omega
      rw [← Finset.sum_filter, hsub, Finset.sum_union]
      · congr 1 <;> (split_ifs <;> simp)
      · rw [Finset.disjoint_left]
        intro l hl1 hl2
        by_cases hl : 0 < k.val <;> by_cases hr : k.val + 1 < N
        · simp only [dif_pos hl, dif_pos hr, Finset.mem_singleton, Fin.ext_iff] at hl1 hl2; omega
        · simp [dif_neg hr] at hl2
        · simp [dif_neg hl] at hl1
        · simp [dif_neg hl] at hl1
    rw [hsplit, hleft, hright]; push_cast; rfl
  simp only [Matrix.mulVec, dotProduct, schrMat, Pi.smul_apply, smul_eq_mul, lam]
  have hrow : ∑ l : Fin N,
      (if k.val = l.val then v else if k.val + 1 = l.val ∨ l.val + 1 = k.val then α else 0) * u l =
      v * u k + α * ∑ l : Fin N, (if k.val + 1 = l.val ∨ l.val + 1 = k.val then u l else 0) := by
    have : ∀ l : Fin N,
        (if k.val = l.val then v else if k.val + 1 = l.val ∨ l.val + 1 = k.val then α else 0) * u l =
        (if k.val = l.val then v * u l else 0) +
        α * (if k.val + 1 = l.val ∨ l.val + 1 = k.val then u l else 0) := fun l => by
      by_cases h0 : k.val = l.val
      · have h1 : ¬(k.val + 1 = l.val ∨ l.val + 1 = k.val) := by omega
        simp [h0, h1]
      · by_cases h1 : k.val + 1 = l.val ∨ l.val + 1 = k.val <;> simp [h0, h1]
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [show k.val ≠ l.val from fun h => hl (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrow, hsum_nb, htrig]
  have huk : u k = (Real.sin (((k.val + 1 : ℕ) : ℝ) * θ) : ℂ) := by dsimp only [u]; rw [hsin_eq]
  rw [huk]
  have hcos_eq : (Real.cos ((j : ℝ) * Real.pi / ((N + 1 : ℕ) : ℝ)) : ℂ) = (Real.cos θ : ℂ) := rfl
  rw [hcos_eq]; push_cast; ring

/-! ### Part 5: Discrete Schrödinger Wronskian and basis expansion -/

private lemma part5 (v : ℤ → ℂ) (α E : ℂ) (f g : ℤ → ℂ)
    (hα : α ≠ 0) (hf : IsDiscSchrSol v α E f) (hg : IsDiscSchrSol v α E g) :
    (∀ k : ℤ, discWronskian f g k = discWronskian f g 0) ∧
    (discWronskian f g 0 ≠ 0 →
      ∀ φ : ℤ → ℂ, IsDiscSchrSol v α E φ → ∀ k : ℤ,
        φ k = (discWronskian φ g 0 / discWronskian f g 0) * f k +
              (discWronskian f φ 0 / discWronskian f g 0) * g k) := by
  have hstep : ∀ k : ℤ, discWronskian f g k = discWronskian f g (k - 1) := by
    intro k
    have h1 := hf k
    have h2 := hg k
    have hm : α * (discWronskian f g k - discWronskian f g (k - 1)) = 0 := by
      dsimp only [discWronskian]
      rw [show k - 1 + 1 = k by ring]
      linear_combination g k * h1 - f k * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hα)
  have hconst : ∀ k : ℤ, discWronskian f g k = discWronskian f g 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [hstep ((n : ℤ) + 1), add_sub_cancel_right, ih]
    | pred n ih => rw [← hstep (-(n : ℤ)), ih]
  refine ⟨hconst, fun hW φ hφ k => ?_⟩
  have hstep_fg : ∀ {a b : ℤ → ℂ}, IsDiscSchrSol v α E a → IsDiscSchrSol v α E b →
      ∀ j : ℤ, discWronskian a b j = discWronskian a b 0 := by
    intro a b ha hb j
    have hs : ∀ t : ℤ, discWronskian a b t = discWronskian a b (t - 1) := fun t => by
      have hm : α * (discWronskian a b t - discWronskian a b (t - 1)) = 0 := by
        dsimp only [discWronskian]; rw [show t - 1 + 1 = t by ring]
        linear_combination b t * ha t - a t * hb t
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hα)
    induction j using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [hs ((n : ℤ) + 1), add_sub_cancel_right, ih]
    | pred n ih => rw [← hs (-(n : ℤ)), ih]
  have h1 := hstep_fg hφ hg k
  have h2 := hstep_fg hf hφ k
  have h3 := hconst k
  have hid : discWronskian f g k * φ k =
      discWronskian φ g k * f k + discWronskian f φ k * g k := by
    dsimp only [discWronskian]; ring
  rw [h1, h2, h3] at hid
  field_simp [hW]
  linear_combination hid

/-! ### Part 6: Purely imaginary reflection symmetry -/

private lemma part6 (B : ℝ → ℝ) (N : ℕ) (α : ℝ) (E : ℂ) :
    let V : ℝ → ℂ := fun x => -Complex.I * (B x : ℂ)
    let H := schrMat V N (α : ℂ)
    signDiag N * conjMat H * signDiag N = -H ∧
    (((-star E) • (1 : Matrix (Fin N) (Fin N) ℂ) - H).det) =
      (-1 : ℂ) ^ N * star ((E • (1 : Matrix (Fin N) (Fin N) ℂ) - H).det) := by
  intro V H
  have hconj : signDiag N * conjMat H * signDiag N = -H := by
    ext i j
    simp only [signDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, conjMat, H, schrMat,
      Matrix.neg_apply, V]
    by_cases h0 : i.val = j.val
    · simp only [h0, ↓reduceIte, Complex.star_def, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, neg_neg]
      have hp : (-1 : ℂ) ^ j.val * (-1 : ℂ) ^ j.val = 1 := by
        rw [← pow_add, show j.val + j.val = 2 * j.val by ring, pow_mul]; norm_num
      calc (-1 : ℂ) ^ j.val * (Complex.I * (B ((j.val : ℝ) / (N : ℝ)) : ℂ)) * (-1 : ℂ) ^ j.val
          = ((-1 : ℂ) ^ j.val * (-1 : ℂ) ^ j.val) * (Complex.I * (B ((j.val : ℝ) / (N : ℝ)) : ℂ)) := by ring
        _ = -(-Complex.I * (B ((j.val : ℝ) / (N : ℝ)) : ℂ)) := by rw [hp]; ring
    · by_cases h1 : i.val + 1 = j.val
      · simp only [h0, h1, true_or, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        rw [← h1, pow_succ]
        have hp : (-1 : ℂ) ^ i.val * (-1 : ℂ) ^ i.val = 1 := by
          rw [← pow_add, show i.val + i.val = 2 * i.val by ring, pow_mul]; norm_num
        calc (-1 : ℂ) ^ i.val * (α : ℂ) * ((-1 : ℂ) ^ i.val * -1)
            = -(((-1 : ℂ) ^ i.val * (-1 : ℂ) ^ i.val) * (α : ℂ)) := by ring
          _ = -(α : ℂ) := by rw [hp, one_mul]
      · by_cases h2 : j.val + 1 = i.val
        · simp only [h0, h2, or_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          rw [← h2, pow_succ]
          have hp : (-1 : ℂ) ^ j.val * (-1 : ℂ) ^ j.val = 1 := by
            rw [← pow_add, show j.val + j.val = 2 * j.val by ring, pow_mul]; norm_num
          calc (-1 : ℂ) ^ j.val * -1 * (α : ℂ) * (-1 : ℂ) ^ j.val
              = -(((-1 : ℂ) ^ j.val * (-1 : ℂ) ^ j.val) * (α : ℂ)) := by ring
            _ = -(α : ℂ) := by rw [hp, one_mul]
        · simp [h0, h1, h2]
  have hDsq : (signDiag N).det * (signDiag N).det = 1 := by
    rw [← Matrix.det_mul]
    have : signDiag N * signDiag N = 1 := by
      ext i j
      simp only [signDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · rw [← pow_add, show i.val + i.val = 2 * i.val by ring, pow_mul]; norm_num
      · rfl
    rw [this, Matrix.det_one]
  refine ⟨hconj, ?_⟩
  have hmat : (-star E) • (1 : Matrix (Fin N) (Fin N) ℂ) - H =
      -(signDiag N * conjMat (E • (1 : Matrix (Fin N) (Fin N) ℂ) - H) * signDiag N) := by
    have hD1 : signDiag N * signDiag N = 1 := by
      ext i j
      simp only [signDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs
      · rw [← pow_add, show i.val + i.val = 2 * i.val by ring, pow_mul]; norm_num
      · rfl
    have hc : conjMat (E • (1 : Matrix (Fin N) (Fin N) ℂ) - H) =
        star E • (1 : Matrix (Fin N) (Fin N) ℂ) - conjMat H := by
      ext i j
      simp only [conjMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        map_sub, map_mul]
      split_ifs <;> simp
    rw [hc, Matrix.mul_sub, Matrix.sub_mul, hconj,
      show signDiag N * (star E • (1 : Matrix (Fin N) (Fin N) ℂ)) * signDiag N =
        star E • (signDiag N * signDiag N) by simp [Matrix.mul_smul, Matrix.smul_mul], hD1]
    ext i j; simp; ring
  have hdet_conj : ∀ M : Matrix (Fin N) (Fin N) ℂ, (conjMat M).det = star M.det := by
    intro M
    change (M.map (starRingEnd ℂ)).det = starRingEnd ℂ M.det
    exact (RingHom.map_det (starRingEnd ℂ) M).symm
  rw [hmat, Matrix.det_neg, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, hdet_conj,
    show (signDiag N).det * star (E • 1 - H).det * (signDiag N).det =
      ((signDiag N).det * (signDiag N).det) * star (E • 1 - H).det by ring,
    hDsq, one_mul]

/-! ### Part 7: Affine potential scaling, Lommel recurrence, and exact spectral symmetry -/

private lemma part7_scale (V0 γ : ℂ) (N : ℕ) (α E : ℂ) (k : ℕ) (hγ : γ ≠ 0) :
    (energyBlockGen (fun x => V0 + γ * (x : ℂ)) N α α E k).det =
      γ ^ k * (energyBlockGen (fun x => (x : ℂ)) N (α / γ) (α / γ) ((E - V0) / γ) k).det := by
  have hmat : energyBlockGen (fun x => V0 + γ * (x : ℂ)) N α α E k =
      γ • energyBlockGen (fun x => (x : ℂ)) N (α / γ) (α / γ) ((E - V0) / γ) k := by
    ext i j
    simp only [energyBlockGen, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> field_simp [hγ] <;> ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

private lemma part7_lommel (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) (hN : 0 < N) (hα : α ≠ 0) :
    let w : ℂ := Complex.I * E
    let ν : ℂ := (N : ℂ) * (w - 1) / 2
    let z : ℂ := Complex.I * (α : ℂ) * (N : ℂ)
    let φ : ℕ → ℂ := fun m => (energyBlock affinePot N α E m).det / (α : ℂ) ^ m
    φ 0 = 1 ∧ φ 1 = 2 * ν / z ∧
    φ (k + 2) = (2 * ((k + 1 : ℕ) + ν) / z) * φ (k + 1) - φ k := by
  intro w ν z φ
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have hz0 : z ≠ 0 := mul_ne_zero (mul_ne_zero hI0 hα0) hN0
  refine ⟨?_, ?_, ?_⟩
  · simp [φ, energyBlock_det_zero]
  · dsimp only [φ, ν, z, w]
    rw [energyBlock_det_one, pow_one, affinePot]
    push_cast
    field_simp [hN0, hα0, hI0]
    ring_nf; rw [Complex.I_sq]; ring
  · dsimp only [φ, ν, z, w]
    rw [energyBlock_det_rec, affinePot]
    push_cast
    field_simp [hN0, hα0, hI0]
    ring_nf; rw [Complex.I_sq]; ring

private lemma part7_sym (N : ℕ) (α : ℝ) (E : ℂ) (hN : 0 < N) :
    let H := schrMat affinePot N (α : ℂ)
    signDiag N * revMat N * H * revMat N * signDiag N =
      -H - (2 * Complex.I / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) ∧
    (((-(2 * Complex.I / (N : ℂ)) - E) • (1 : Matrix (Fin N) (Fin N) ℂ) - H).det) =
      (-1 : ℂ) ^ N * (E • (1 : Matrix (Fin N) (Fin N) ℂ) - H).det := by
  intro H
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hDR_mul : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      signDiag N * revMat N * M * revMat N * signDiag N =
        fun i j => (-1 : ℂ) ^ (i.val + j.val) * M ⟨N - 1 - i.val, by omega⟩ ⟨N - 1 - j.val, by omega⟩ := by
    intro M
    ext i j
    have hRmul : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N),
        (revMat N * A * revMat N) a b = A ⟨N - 1 - a.val, by omega⟩ ⟨N - 1 - b.val, by omega⟩ := by
      intro A a b
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨N - 1 - b.val, by omega⟩]
      · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨N - 1 - a.val, by omega⟩]
        · simp [revMat, show a.val + (N - 1 - a.val) + 1 = N by omega,
            show N - 1 - b.val + b.val + 1 = N by omega]
        · intro x _ hx
          have : a.val + x.val + 1 ≠ N := fun heq => hx (Fin.ext (by dsimp; have := a.isLt; have := x.isLt; omega))
          simp [revMat, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy
        have : y.val + b.val + 1 ≠ N := fun heq => hy (Fin.ext (by dsimp; have := b.isLt; have := y.isLt; omega))
        simp [revMat, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [show signDiag N * revMat N * M * revMat N * signDiag N =
      signDiag N * (revMat N * M * revMat N) * signDiag N by simp [Matrix.mul_assoc]]
    simp only [signDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, hRmul]
    rw [pow_add]; ring
  have hconj : signDiag N * revMat N * H * revMat N * signDiag N =
      -H - (2 * Complex.I / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hDR_mul]
    ext i j
    simp only [H, schrMat, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, affinePot]
    by_cases h0 : i.val = j.val
    · have hi : N - 1 - i.val = N - 1 - j.val := by omega
      simp only [h0, hi, ↓reduceIte, show j.val + j.val = 2 * j.val by ring, pow_mul, neg_one_sq,
        one_pow, one_mul]
      have hcast : ((N - 1 - j.val : ℕ) : ℝ) = (N : ℝ) - 1 - (j.val : ℝ) := by
        have hj := j.isLt
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [hcast, if_pos (Fin.ext h0)]; push_cast; field_simp [hN0]; ring
    · have hne : N - 1 - i.val ≠ N - 1 - j.val := by omega
      by_cases h1 : i.val + 1 = j.val
      · have h2 : N - 1 - j.val + 1 = N - 1 - i.val := by omega
        have hp : (-1 : ℂ) ^ (i.val + j.val) = -1 := by
          rw [← h1, show i.val + (i.val + 1) = 2 * i.val + 1 by ring, pow_succ, pow_mul]; norm_num
        have hfin : i ≠ j := fun h => h0 (congrArg Fin.val h)
        simp [h0, hne, h1, h2, hp, hfin]
      · by_cases h2 : j.val + 1 = i.val
        · have h1' : N - 1 - i.val + 1 = N - 1 - j.val := by omega
          have hp : (-1 : ℂ) ^ (i.val + j.val) = -1 := by
            rw [← h2, show j.val + 1 + j.val = 2 * j.val + 1 by ring, pow_succ, pow_mul]; norm_num
          have hfin : i ≠ j := fun h => h0 (congrArg Fin.val h)
          simp [h0, hne, h1', h2, hp, hfin]
        · have h1' : N - 1 - i.val + 1 ≠ N - 1 - j.val := by omega
          have h2' : N - 1 - j.val + 1 ≠ N - 1 - i.val := by omega
          have hfin : i ≠ j := fun h => h0 (congrArg Fin.val h)
          simp [h0, hne, h1, h2, h1', h2', hfin]
  have hDR_inv : (signDiag N * revMat N) * (revMat N * signDiag N) = 1 := by
    rw [show signDiag N * revMat N * (revMat N * signDiag N) =
      signDiag N * (revMat N * revMat N) * signDiag N by simp [Matrix.mul_assoc]]
    have hR2 : revMat N * revMat N = 1 := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨N - 1 - i.val, by omega⟩]
      · by_cases h : i = j
        · subst h; simp [revMat, Matrix.one_apply, show i.val + (N - 1 - i.val) + 1 = N by omega,
            show N - 1 - i.val + i.val + 1 = N by omega]
        · have : N - 1 - i.val + j.val + 1 ≠ N := fun heq => h (Fin.ext (by have := i.isLt; have := j.isLt; omega))
          simp [revMat, Matrix.one_apply, h, this]
      · intro x _ hx
        have : i.val + x.val + 1 ≠ N := fun heq => hx (Fin.ext (by dsimp; have := i.isLt; have := x.isLt; omega))
        simp [revMat, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hR2, Matrix.mul_one]
    ext i j
    simp only [signDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs
    · rw [← pow_add, show i.val + i.val = 2 * i.val by ring, pow_mul]; norm_num
    · rfl
  refine ⟨hconj, ?_⟩
  have hmat : (-(2 * Complex.I / (N : ℂ)) - E) • (1 : Matrix (Fin N) (Fin N) ℂ) - H =
      -(signDiag N * revMat N * (E • (1 : Matrix (Fin N) (Fin N) ℂ) - H) * revMat N * signDiag N) := by
    rw [show signDiag N * revMat N * (E • 1 - H) * revMat N * signDiag N =
      E • (signDiag N * revMat N * (revMat N * signDiag N)) -
      signDiag N * revMat N * H * revMat N * signDiag N by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc],
      hDR_inv, hconj]
    ext i j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hmat, Matrix.det_neg, Fintype.card_fin]
  have hdet_mul : (signDiag N * revMat N * (E • 1 - H) * revMat N * signDiag N).det =
      (E • 1 - H).det := by
    have h1 : (signDiag N * revMat N).det * (revMat N * signDiag N).det = 1 := by
      rw [← Matrix.det_mul, hDR_inv, Matrix.det_one]
    rw [show signDiag N * revMat N * (E • 1 - H) * revMat N * signDiag N =
      (signDiag N * revMat N) * (E • 1 - H) * (revMat N * signDiag N) by simp [Matrix.mul_assoc],
      Matrix.det_mul, Matrix.det_mul]
    linear_combination (E • 1 - H).det * h1
  rw [hdet_mul]

/-! ### Part 8: Theorem 1(5) — Non-convergent banded locally Toeplitz symbol -/

private lemma ex5_block_charpoly (N : ℕ) :
    (ex5Mat N).charpoly = (ex5Even N).charpoly * (ex5Odd N).charpoly := by
  let e : Fin ((N + 1) / 2) ⊕ Fin (N / 2) ≃ Fin N :=
    { toFun := fun s => match s with
        | Sum.inl r => ⟨2 * r.val, by omega⟩
        | Sum.inr r => ⟨2 * r.val + 1, by omega⟩
      invFun := fun i =>
        if h : i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
        else Sum.inr ⟨i.val / 2, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl r =>
          have : (2 * r.val) % 2 = 0 := by omega
          simp only [dif_pos this]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | inr r =>
          have : (2 * r.val + 1) % 2 ≠ 0 := by omega
          simp only [dif_neg this]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      right_inv := fun i => by
        by_cases h : i.val % 2 = 0
        · simp only [dif_pos h]; exact Fin.ext (by dsimp; omega)
        · simp only [dif_neg h]; exact Fin.ext (by dsimp; omega) }
  have hblk : (ex5Mat N).reindex e.symm e.symm =
      Matrix.fromBlocks (ex5Even N) 0 0 (ex5Odd N) := by
    ext i j
    cases i with
    | inl r =>
      cases j with
      | inl s => simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, ex5Even]
      | inr s =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ex5Mat, e]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    | inr r =>
      cases j with
      | inl s =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, ex5Mat, e]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      | inr s => simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, ex5Odd]
  rw [← Matrix.charpoly_reindex e.symm (ex5Mat N), hblk, Matrix.charpoly_fromBlocks_zero₁₂]

private lemma ex5_odd_even_charpoly (m : ℕ) :
    (ex5Odd (2 * m)).charpoly = Polynomial.X ^ m := by
  by_cases hm : m = 0
  · subst hm; simp [Matrix.charpoly_isEmpty]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let A : Matrix (Fin m) (Fin m) ℂ := fun i j =>
    if i.val = j.val then (2 * (i.val : ℂ) + 1 - (m : ℂ))
    else if j.val = i.val + 1 then 1
    else if i.val = j.val + 1 then -(((j.val + 1 : ℕ) : ℂ) * ((m : ℂ) - ((j.val + 1 : ℕ) : ℂ)))
    else 0
  -- Similarity: D * ((m : ℂ) • oddM) * D⁻¹ = A with D = diag(m^i)
  let oddM : Matrix (Fin m) (Fin m) ℂ :=
    (ex5Odd (2 * m)).reindex (finCongr (Nat.mul_div_right m (by decide : 0 < 2)))
      (finCongr (Nat.mul_div_right m (by decide : 0 < 2)))
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i => (m : ℂ) ^ i.val
  let Dinv : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i => ((m : ℂ) ^ i.val)⁻¹
  have hDinv : D * Dinv = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs
    · exact mul_inv_cancel₀ (pow_ne_zero _ hm0)
    · rfl
  have hsimA : D * ((m : ℂ) • oddM) * Dinv = A := by
    ext i j
    simp only [D, Dinv, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
      oddM, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      Fin.val_cast, ex5Odd, ex5Mat, A]
    by_cases h0 : i.val = j.val
    · have h2 : 2 * j.val + 1 = 2 * i.val + 1 := by omega
      simp only [h0, h2, ↓reduceIte]
      have hp : (m : ℂ) ^ j.val * ((m : ℂ) ^ j.val)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hm0)
      rw [h0]
      push_cast
      calc (m : ℂ) ^ j.val * ((m : ℂ) * (2 * ((2 * (j.val : ℂ) + 1 + (2 * (j.val : ℂ) + 1)) /
              (2 * (2 * (m : ℂ)))) - 1)) * ((m : ℂ) ^ j.val)⁻¹
          = ((m : ℂ) ^ j.val * ((m : ℂ) ^ j.val)⁻¹) *
              ((m : ℂ) * (2 * ((2 * (j.val : ℂ) + 1 + (2 * (j.val : ℂ) + 1)) /
                (2 * (2 * (m : ℂ)))) - 1)) := by ring
        _ = 2 * (j.val : ℂ) + 1 - (m : ℂ) := by rw [hp, one_mul]; field_simp [hm0]; ring
    · by_cases h1 : j.val = i.val + 1
      · have hne2 : 2 * j.val + 1 ≠ 2 * i.val + 1 := by omega
        have hadd2 : 2 * j.val + 1 = 2 * i.val + 1 + 2 := by omega
        rw [if_neg h0, if_pos h1, if_neg hne2, if_pos hadd2, h1, pow_succ]
        field_simp [hm0]
      · by_cases h2 : i.val = j.val + 1
        · have hne2 : 2 * j.val + 1 ≠ 2 * i.val + 1 := by omega
          have hne_add : 2 * j.val + 1 ≠ 2 * i.val + 1 + 2 := by omega
          have hsub2 : 2 * i.val + 1 = 2 * j.val + 1 + 2 := by omega
          rw [if_neg h0, if_neg h1, if_pos h2, if_neg hne2, if_neg hne_add, if_pos hsub2, h2, pow_succ]
          push_cast; field_simp [hm0]; ring
        · have hne2 : 2 * j.val + 1 ≠ 2 * i.val + 1 := by omega
          have hne_add : 2 * j.val + 1 ≠ 2 * i.val + 1 + 2 := by omega
          have hne_sub : 2 * i.val + 1 ≠ 2 * j.val + 1 + 2 := by omega
          rw [if_neg h0, if_neg h1, if_neg h2, if_neg hne2, if_neg hne_add, if_neg hne_sub]
          ring
  -- Explicit upper-triangular basis P_{i, j} = descFactorial j i sending A to strictly upper triangular N
  let P : Matrix (Fin m) (Fin m) ℂ := fun i j => (Nat.descFactorial j.val i.val : ℂ)
  let N : Matrix (Fin m) (Fin m) ℂ := fun i j =>
    if i.val = j.val + 1 then (((j.val + 1 : ℕ) : ℂ) - (m : ℂ)) else 0
  have hP_upper : P.IsUpperTriangular := by
    intro i j hij
    simp only [P]
    exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.mpr hij
  have hP_unit : IsUnit P.det := by
    rw [Matrix.det_of_isUpperTriangular hP_upper]
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_) |>.isUnit
    simp only [P, Nat.descFactorial_self]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.val)
  have hAP : A * P = P * N := by
    ext i j
    have hLHS : (A * P) i j =
        (2 * (i.val : ℂ) + 1 - (m : ℂ)) * (Nat.descFactorial j.val i.val : ℂ) +
        (Nat.descFactorial j.val (i.val + 1) : ℂ) -
        (i.val : ℂ) * ((m : ℂ) - (i.val : ℂ)) * (Nat.descFactorial j.val (i.val - 1) : ℂ) := by
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin m, A i k * P k j =
          (if i.val = k.val then (2 * (i.val : ℂ) + 1 - (m : ℂ)) * P k j else 0) +
          (if k.val = i.val + 1 then P k j else 0) +
          (if i.val = k.val + 1 then -((i.val : ℂ) * ((m : ℂ) - (i.val : ℂ))) * P k j else 0) := by
        intro k; dsimp only [A]
        by_cases h0 : i.val = k.val
        · have h1 : k.val ≠ i.val + 1 := by omega
          have h2 : i.val ≠ k.val + 1 := by omega
          rw [if_pos h0, if_pos h0, if_neg h1, if_neg h2, add_zero, add_zero]
        · by_cases h1 : k.val = i.val + 1
          · have h2 : i.val ≠ k.val + 1 := by omega
            rw [if_neg h0, if_pos h1, if_neg h0, if_pos h1, if_neg h2, zero_add, add_zero, one_mul]
          · by_cases h2 : i.val = k.val + 1
            · rw [if_neg h0, if_neg h1, if_pos h2, if_neg h0, if_neg h1, if_pos h2,
                zero_add, zero_add]
              have hki : ((k.val + 1 : ℕ) : ℂ) = (i.val : ℂ) := by exact_mod_cast h2.symm
              rw [hki]
            · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h0, if_neg h1, if_neg h2,
                add_zero, add_zero, zero_mul]
      simp_rw [hterm, Finset.sum_add_distrib]
      have s0 : ∑ k : Fin m, (if i.val = k.val then (2 * (i.val : ℂ) + 1 - (m : ℂ)) * P k j else 0) =
          (2 * (i.val : ℂ) + 1 - (m : ℂ)) * P i j := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [show i.val ≠ k.val from fun h => hk (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have s1 : ∑ k : Fin m, (if k.val = i.val + 1 then P k j else 0) =
          (Nat.descFactorial j.val (i.val + 1) : ℂ) := by
        by_cases hi : i.val + 1 < m
        · rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
          · simp [P]
          · intro k _ hk; simp [show k.val ≠ i.val + 1 from fun h => hk (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · have hlt : j.val < i.val + 1 := by have := j.isLt; omega
            rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
          · intro k _
            have : k.val ≠ i.val + 1 := by have := k.isLt; omega
            simp [this]
      have s2 : ∑ k : Fin m,
            (if i.val = k.val + 1 then -((i.val : ℂ) * ((m : ℂ) - (i.val : ℂ))) * P k j else 0) =
          -((i.val : ℂ) * ((m : ℂ) - (i.val : ℂ)) * (Nat.descFactorial j.val (i.val - 1) : ℂ)) := by
        by_cases hi : 0 < i.val
        · rw [Finset.sum_eq_single ⟨i.val - 1, by have := i.isLt; omega⟩]
          · rw [if_pos (by dsimp; omega)]; dsimp only [P]; ring
          · intro k _ hk
            have : i.val ≠ k.val + 1 := fun h => hk (Fin.ext (by dsimp; omega))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hi0 : i.val = 0 := by omega
          simp [hi0]
      rw [s0, s1, s2]; dsimp only [P]; ring
    have hRHS : (P * N) i j =
        (((j.val + 1 : ℕ) : ℂ) - (m : ℂ)) * (Nat.descFactorial (j.val + 1) i.val : ℂ) := by
      rw [Matrix.mul_apply]
      by_cases hj : j.val + 1 < m
      · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
        · simp [P, N]; ring
        · intro k _ hk
          have : k.val ≠ j.val + 1 := fun h => hk (Fin.ext h)
          simp [N, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · have hjm : j.val + 1 = m := by have := j.isLt; omega
          simp [hjm]
        · intro k _
          have : k.val ≠ j.val + 1 := by have := k.isLt; omega
          simp [N, this]
    rw [hLHS, hRHS]
    cases hi : i.val with
    | zero => simp [Nat.descFactorial_zero, Nat.descFactorial_succ]; ring
    | succ r =>
      have hsub1 : (Nat.descFactorial j.val (r + 1) : ℂ) =
          ((j.val : ℂ) - (r : ℂ)) * (Nat.descFactorial j.val r : ℂ) := by
        rw [Nat.descFactorial_succ]
        by_cases hrj : r ≤ j.val
        · rw [Nat.cast_mul, Nat.cast_sub hrj]
        · have hzero : j.val.descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [hzero]; simp
      have hsub2 : (Nat.descFactorial j.val (r + 2) : ℂ) =
          ((j.val : ℂ) - (r : ℂ) - 1) * (Nat.descFactorial j.val (r + 1) : ℂ) := by
        rw [Nat.descFactorial_succ]
        by_cases hrj : r + 1 ≤ j.val
        · rw [Nat.cast_mul, Nat.cast_sub hrj]; push_cast; ring
        · have hzero : j.val.descFactorial (r + 1) = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [hzero, Nat.cast_zero, mul_zero]
          simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : j.val < r + 2)]
      have hsucc : (Nat.descFactorial (j.val + 1) (r + 1) : ℂ) =
          ((j.val : ℂ) + 1) * (Nat.descFactorial j.val r : ℂ) := by
        have := Nat.succ_descFactorial_succ j.val r
        exact_mod_cast this
      simp only [Nat.add_sub_cancel, hsub2, hsub1, hsucc]
      push_cast; ring
  have hcharA : A.charpoly = Polynomial.X ^ m := by
    have hPinv : P⁻¹ * A * P = N := by
      rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mul]
    have hc : A.charpoly = N.charpoly := by
      rw [← hPinv, Matrix.charpoly_mul_comm (P⁻¹ * A) P, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mul]
    rw [hc]
    have hN_lower : Nᵀ.IsUpperTriangular := by
      intro i j hij
      have hji : j.val < i.val := hij
      change (if j.val = i.val + 1 then (((i.val + 1 : ℕ) : ℂ) - (m : ℂ)) else 0) = 0
      rw [if_neg (by omega)]
    have hcm_upper : Nᵀ.charmatrix.IsUpperTriangular := by
      intro i j hij
      have hzero : N j i = 0 := hN_lower hij
      have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
      simp [Matrix.charmatrix, hne, hzero]
    rw [← Matrix.charpoly_transpose, Matrix.charpoly, Matrix.det_of_isUpperTriangular hcm_upper]
    have hdiag : ∀ i : Fin m, Nᵀ.charmatrix i i = Polynomial.X := fun i => by
      have hzero : N i i = 0 := by
        change (if i.val = i.val + 1 then (((i.val + 1 : ℕ) : ℂ) - (m : ℂ)) else 0) = 0
        rw [if_neg (by omega)]
      simp [Matrix.charmatrix, hzero]
    rw [Finset.prod_congr rfl fun i _ => hdiag i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hchar_scaled : ((m : ℂ) • oddM).charpoly = Polynomial.X ^ m := by
    have hDinv_l : Dinv * D = 1 := by
      ext i j
      simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs
      · exact inv_mul_cancel₀ (pow_ne_zero _ hm0)
      · rfl
    have h1 : (D * ((m : ℂ) • oddM) * Dinv).charpoly = ((m : ℂ) • oddM).charpoly := by
      rw [Matrix.charpoly_mul_comm (D * ((m : ℂ) • oddM)) Dinv, ← Matrix.mul_assoc,
        hDinv_l, Matrix.one_mul]
    rw [hsimA, hcharA] at h1
    exact h1.symm
  have hscale_cp : ∀ (M : Matrix (Fin m) (Fin m) ℂ) (c : ℂ), c ≠ 0 →
      (c • M).charpoly = Polynomial.X ^ m → M.charpoly = Polynomial.X ^ m := by
    intro M c hc hM
    refine Polynomial.funext fun t => ?_
    have ht := congrArg (Polynomial.eval (c * t)) hM
    rw [eval_charpoly_eq, Polynomial.eval_pow, Polynomial.eval_X] at ht ⊢
    have hmat : (c * t) • (1 : Matrix (Fin m) (Fin m) ℂ) - c • M = c • (t • 1 - M) := by
      ext i j; simp [smul_eq_mul]; ring
    rw [hmat, Matrix.det_smul, Fintype.card_fin, mul_pow] at ht
    exact mul_left_cancel₀ (pow_ne_zero m hc) ht
  have hoddM_cp := hscale_cp oddM (m : ℂ) hm0 hchar_scaled
  rwa [show oddM = (ex5Odd (2 * m)).reindex (finCongr (Nat.mul_div_right m (by decide : 0 < 2)))
      (finCongr (Nat.mul_div_right m (by decide : 0 < 2))) from rfl,
    Matrix.charpoly_reindex] at hoddM_cp

private lemma ex5_odd_size_det (m : ℕ) :
    let N := 2 * m + 1
    let s : ℝ := (m : ℝ) + 1 / 2
    ‖(ex5Odd N).det‖ = (∏ j ∈ Finset.range m, |s - ((j + 1 : ℕ) : ℝ)|) / s ^ m ∧
    ‖(ex5Even N).det‖ = (∏ j ∈ Finset.range (m + 1), |s - ((j + 1 : ℕ) : ℝ)|) / s ^ (m + 1) ∧
    0 < ‖(ex5Mat N).det‖ ∧
    -Real.log (6 * Real.exp 1) ≤ Real.log ‖(ex5Mat N).det‖ / (N : ℝ) := by
  intro N s
  have hNpos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_eq : (2 : ℝ) * s = (N : ℝ) := by dsimp only [s, N]; push_cast; ring
  have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  -- Recurrence lemma for odd-indexed block: P_k = ∏_{j=1}^k (j - s)
  have htri_odd : ∀ k : ℕ,
      (triMat (fun r => (2 * (r : ℂ) + 1 - (s : ℂ)))
        (fun r => -(((r + 1 : ℕ) : ℂ) * ((s : ℂ) - ((r + 1 : ℕ) : ℂ)) / (s : ℂ)))
        (fun _ => (s : ℂ)) k).det =
      ∏ j ∈ Finset.range k, (((j + 1 : ℕ) : ℂ) - (s : ℂ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [triMat_det_zero]
      | 1 => rw [triMat_det_one]; simp
      | k + 2 =>
        rw [triMat_det_succ_succ, ih (k + 1) (by omega), ih k (by omega),
          Finset.prod_range_succ _ (k + 1), Finset.prod_range_succ _ k]
        push_cast; field_simp [hs_c]; ring
  -- Recurrence lemma for even-indexed block (reversed): Q_k = ∏_{j=1}^k (s - j)
  have htri_even : ∀ k : ℕ,
      (triMat (fun r => ((s : ℂ) - 1 - 2 * (r : ℂ)))
        (fun _ => (s : ℂ))
        (fun r => -(((r + 1 : ℕ) : ℂ) * ((s : ℂ) - ((r + 1 : ℕ) : ℂ)) / (s : ℂ))) k).det =
      ∏ j ∈ Finset.range k, ((s : ℂ) - ((j + 1 : ℕ) : ℂ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [triMat_det_zero]
      | 1 => rw [triMat_det_one]; simp
      | k + 2 =>
        rw [triMat_det_succ_succ, ih (k + 1) (by omega), ih k (by omega),
          Finset.prod_range_succ _ (k + 1), Finset.prod_range_succ _ k]
        push_cast; field_simp [hs_c]; ring
  have hodd_det : ‖(ex5Odd N).det‖ = (∏ j ∈ Finset.range m, |s - ((j + 1 : ℕ) : ℝ)|) / s ^ m := by
    have hcard : N / 2 = m := by dsimp only [N]; omega
    let R := revMat m
    have hR2 : R * R = 1 := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨m - 1 - i.val, by have := i.isLt; omega⟩]
      · by_cases h : i = j
        · subst h; simp [R, revMat, Matrix.one_apply, show i.val + (m - 1 - i.val) + 1 = m by have := i.isLt; omega,
            show m - 1 - i.val + i.val + 1 = m by have := i.isLt; omega]
        · have : m - 1 - i.val + j.val + 1 ≠ m := fun heq => h (Fin.ext (by have := i.isLt; have := j.isLt; omega))
          simp [R, revMat, Matrix.one_apply, h, this]
      · intro x _ hx
        have : i.val + x.val + 1 ≠ m := fun heq => hx (Fin.ext (by dsimp; have := i.isLt; have := x.isLt; omega))
        simp [R, revMat, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdet_eq : (s : ℂ) ^ m * (ex5Odd N).det =
        ∏ j ∈ Finset.range m, (((j + 1 : ℕ) : ℂ) - (s : ℂ)) := by
      rw [← htri_odd m]
      have hmat : R * ((s : ℂ) • (ex5Odd N).reindex (finCongr hcard) (finCongr hcard)) * R =
          triMat (fun r => (2 * (r : ℂ) + 1 - (s : ℂ)))
            (fun r => -(((r + 1 : ℕ) : ℂ) * ((s : ℂ) - ((r + 1 : ℕ) : ℂ)) / (s : ℂ)))
            (fun _ => (s : ℂ)) m := by
        ext i j
        have hRmul : ∀ (A : Matrix (Fin m) (Fin m) ℂ) (a b : Fin m),
            (R * A * R) a b = A ⟨m - 1 - a.val, by have := a.isLt; omega⟩ ⟨m - 1 - b.val, by have := b.isLt; omega⟩ := by
          intro A a b
          rw [Matrix.mul_apply, Finset.sum_eq_single ⟨m - 1 - b.val, by have := b.isLt; omega⟩]
          · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨m - 1 - a.val, by have := a.isLt; omega⟩]
            · simp [R, revMat, show a.val + (m - 1 - a.val) + 1 = m by have := a.isLt; omega,
                show m - 1 - b.val + b.val + 1 = m by have := b.isLt; omega]
            · intro x _ hx
              have : a.val + x.val + 1 ≠ m := fun heq => hx (Fin.ext (by dsimp; have := a.isLt; have := x.isLt; omega))
              simp [R, revMat, this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y _ hy
            have : y.val + b.val + 1 ≠ m := fun heq => hy (Fin.ext (by dsimp; have := b.isLt; have := y.isLt; omega))
            simp [R, revMat, this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hRmul]
        simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
          finCongr_apply, Fin.val_cast, ex5Odd, ex5Mat, triMat, smul_eq_mul]
        have hN_c : (N : ℂ) = 2 * (s : ℂ) := by exact_mod_cast hs_eq.symm
        have hm_c : (m : ℂ) = (s : ℂ) - 1 / 2 := by dsimp only [s]; push_cast; ring
        have hi := i.isLt; have hj := j.isLt
        by_cases h0 : i.val = j.val
        · have he : 2 * (m - 1 - j.val) + 1 = 2 * (m - 1 - i.val) + 1 := by omega
          rw [if_pos he, if_pos h0, hN_c]
          have hc : ((m - 1 - i.val : ℕ) : ℂ) = (m : ℂ) - 1 - (i.val : ℂ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
          have hsub : ((m - 1 - j.val : ℕ) : ℂ) = (m : ℂ) - 1 - (i.val : ℂ) := by
            rw [show m - 1 - j.val = m - 1 - i.val by omega, hc]
          push_cast; rw [hc, hsub, hm_c]; field_simp [hs_c]; ring
        · have hne : 2 * (m - 1 - j.val) + 1 ≠ 2 * (m - 1 - i.val) + 1 := by omega
          by_cases h1 : i.val + 1 = j.val
          · have h2 : 2 * (m - 1 - i.val) + 1 = 2 * (m - 1 - j.val) + 1 + 2 := by omega
            have hne_add : 2 * (m - 1 - j.val) + 1 ≠ 2 * (m - 1 - i.val) + 1 + 2 := by omega
            rw [if_neg hne, if_neg hne_add, if_pos h2, if_neg h0, if_pos h1, hN_c]
            have hc1 : ((m - 1 - i.val : ℕ) : ℂ) = (m : ℂ) - 1 - (i.val : ℂ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
            have hc2 : ((m - 1 - j.val : ℕ) : ℂ) = (m : ℂ) - 1 - (j.val : ℂ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
            have hji : (j.val : ℂ) = (i.val : ℂ) + 1 := by exact_mod_cast h1.symm
            have hsum_cast : ((2 * (m - 1 - i.val) + 1 + (2 * (m - 1 - j.val) + 1) : ℕ) : ℂ) =
                2 * ((m - 1 - i.val : ℕ) : ℂ) + 2 * ((m - 1 - j.val : ℕ) : ℂ) + 2 := by
              push_cast; ring
            have hjr : ((m - 1 - j.val + 1 : ℕ) : ℂ) = (m : ℂ) - (j.val : ℂ) := by
              rw [Nat.cast_add, Nat.cast_one, hc2]; ring
            rw [hsum_cast, hjr, hc1, hc2, hm_c, hji]
            field_simp [hs_c]; ring
          · by_cases h2 : j.val + 1 = i.val
            · have hadd : 2 * (m - 1 - j.val) + 1 = 2 * (m - 1 - i.val) + 1 + 2 := by omega
              rw [if_neg hne, if_pos hadd, if_neg h0, if_neg h1, if_pos h2, mul_one]
            · have hne_a : 2 * (m - 1 - j.val) + 1 ≠ 2 * (m - 1 - i.val) + 1 + 2 := by omega
              have hne_s : 2 * (m - 1 - i.val) + 1 ≠ 2 * (m - 1 - j.val) + 1 + 2 := by omega
              rw [if_neg hne, if_neg hne_a, if_neg hne_s, if_neg h0, if_neg h1, if_neg h2, mul_zero]
      rw [← hmat, Matrix.det_mul, Matrix.det_mul,
        show R.det * ((s : ℂ) • (ex5Odd N).reindex (finCongr hcard) (finCongr hcard)).det * R.det =
          (R.det * R.det) * ((s : ℂ) • (ex5Odd N).reindex (finCongr hcard) (finCongr hcard)).det by ring,
        ← Matrix.det_mul, hR2, Matrix.det_one, one_mul, Matrix.det_smul, Fintype.card_fin,
        Matrix.det_reindex_self]
    have hnorm := congrArg norm hdet_eq
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
      norm_prod] at hnorm
    have hprod_eq : ∏ j ∈ Finset.range m, ‖(((j + 1 : ℕ) : ℂ) - (s : ℂ))‖ =
        ∏ j ∈ Finset.range m, |s - ((j + 1 : ℕ) : ℝ)| :=
      Finset.prod_congr rfl fun j _ => by
        rw [show (((j + 1 : ℕ) : ℂ) - (s : ℂ)) = ((((j + 1 : ℕ) : ℝ) - s : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    rw [hprod_eq] at hnorm
    exact (eq_div_iff (pow_pos hs_pos m).ne').mpr (by linarith)
  have heven_det : ‖(ex5Even N).det‖ =
      (∏ j ∈ Finset.range (m + 1), |s - ((j + 1 : ℕ) : ℝ)|) / s ^ (m + 1) := by
    have hcard : (N + 1) / 2 = m + 1 := by dsimp only [N]; omega
    have hdet_eq : (s : ℂ) ^ (m + 1) * (ex5Even N).det =
        ∏ j ∈ Finset.range (m + 1), ((s : ℂ) - ((j + 1 : ℕ) : ℂ)) := by
      rw [← htri_even (m + 1)]
      have hmat : (s : ℂ) • (ex5Even N).reindex (finCongr hcard) (finCongr hcard) =
          triMat (fun r => ((s : ℂ) - 1 - 2 * (r : ℂ)))
            (fun _ => (s : ℂ))
            (fun r => -(((r + 1 : ℕ) : ℂ) * ((s : ℂ) - ((r + 1 : ℕ) : ℂ)) / (s : ℂ))) (m + 1) := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
          finCongr_apply, Fin.val_cast, ex5Even, ex5Mat, triMat, smul_eq_mul]
        have hN_c : (N : ℂ) = 2 * (s : ℂ) := by exact_mod_cast hs_eq.symm
        have hm_c : (m : ℂ) = (s : ℂ) - 1 / 2 := by dsimp only [s]; push_cast; ring
        have hi := i.isLt; have hj := j.isLt
        by_cases h0 : i.val = j.val
        · have he : 2 * j.val = 2 * i.val := by omega
          rw [if_pos he, if_pos h0, hN_c]
          have hc : ((m + 1 - 1 - i.val : ℕ) : ℂ) = (m : ℂ) - (i.val : ℂ) := by
            rw [Nat.add_sub_cancel, Nat.cast_sub (by omega)]
          rw [hc, ← h0, hm_c]; push_cast; field_simp [hs_c]; ring
        · have hne : 2 * j.val ≠ 2 * i.val := by omega
          by_cases h1 : i.val + 1 = j.val
          · have h2 : 2 * j.val = 2 * i.val + 2 := by omega
            rw [if_neg hne, if_pos h2, if_neg h0, if_pos h1, mul_one]
          · by_cases h2 : j.val + 1 = i.val
            · have hne_a : 2 * j.val ≠ 2 * i.val + 2 := by omega
              have hsub : 2 * i.val = 2 * j.val + 2 := by omega
              rw [if_neg hne, if_neg hne_a, if_pos hsub, if_neg h0, if_neg h1, if_pos h2, hN_c]
              have hc : ((m + 1 - 1 - i.val + 1 : ℕ) : ℂ) = (m : ℂ) - (i.val : ℂ) + 1 := by
                rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Nat.cast_sub (by omega)]
              have hij : (i.val : ℂ) = (j.val : ℂ) + 1 := by exact_mod_cast h2.symm
              have hsum_cast : ((2 * i.val + 2 * j.val : ℕ) : ℂ) = 2 * (i.val : ℂ) + 2 * (j.val : ℂ) := by
                push_cast; ring
              rw [hsum_cast, hc, hm_c, hij]; field_simp [hs_c]; ring
            · have hne_a : 2 * j.val ≠ 2 * i.val + 2 := by omega
              have hne_s : 2 * i.val ≠ 2 * j.val + 2 := by omega
              rw [if_neg hne, if_neg hne_a, if_neg hne_s, if_neg h0, if_neg h1, if_neg h2, mul_zero]
      rw [← hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_reindex_self]
    have hnorm := congrArg norm hdet_eq
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
      norm_prod] at hnorm
    have hprod_eq : ∏ j ∈ Finset.range (m + 1), ‖((s : ℂ) - ((j + 1 : ℕ) : ℂ))‖ =
        ∏ j ∈ Finset.range (m + 1), |s - ((j + 1 : ℕ) : ℝ)| :=
      Finset.prod_congr rfl fun j _ => by
        rw [show ((s : ℂ) - ((j + 1 : ℕ) : ℂ)) = ((s - ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
    rw [hprod_eq] at hnorm
    exact (eq_div_iff (pow_pos hs_pos (m + 1)).ne').mpr (by linarith)
  have hdet_mat : ‖(ex5Mat N).det‖ = ‖(ex5Even N).det‖ * ‖(ex5Odd N).det‖ := by
    have hcp := congrArg (Polynomial.eval 0) (ex5_block_charpoly N)
    rw [Polynomial.eval_mul, eval_charpoly_eq, eval_charpoly_eq, eval_charpoly_eq] at hcp
    simp only [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin] at hcp
    have hnorm := congrArg norm hcp
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hnorm
    exact hnorm
  have hprod_lb : (∏ j ∈ Finset.range m, |s - ((j + 1 : ℕ) : ℝ)|) ≥ (m.factorial : ℝ) / 2 ^ m := by
    have hterm : ∀ j ∈ Finset.range m,
        |s - ((j + 1 : ℕ) : ℝ)| ≥ (((m - j : ℕ) : ℝ)) / 2 := by
      intro j hj
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hpos : 0 ≤ s - ((j + 1 : ℕ) : ℝ) := by
        dsimp only [s]; push_cast
        have : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj_lt
        linarith
      rw [abs_of_nonneg hpos]
      dsimp only [s]
      rw [Nat.cast_sub hj_lt.le]; push_cast
      have : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj_lt
      linarith
    calc (∏ j ∈ Finset.range m, |s - ((j + 1 : ℕ) : ℝ)|)
        ≥ ∏ j ∈ Finset.range m, (((m - j : ℕ) : ℝ) / 2) :=
          Finset.prod_le_prod (fun j hj => by positivity) hterm
      _ = (∏ j ∈ Finset.range m, ((m - j : ℕ) : ℝ)) / 2 ^ m := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      _ = (m.factorial : ℝ) / 2 ^ m := by
          congr 1
          have hrev : ∏ j ∈ Finset.range m, ((m - j : ℕ) : ℝ) =
              ∏ r ∈ Finset.range m, ((r + 1 : ℕ) : ℝ) :=
            Finset.prod_bij (fun j _ => m - 1 - j)
              (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
              (fun j₁ hj₁ j₂ hj₂ h => by
                have h1 := Finset.mem_range.mp hj₁; have h2 := Finset.mem_range.mp hj₂; omega)
              (fun r hr => ⟨m - 1 - r, Finset.mem_range.mpr (by
                have := Finset.mem_range.mp hr; omega), by
                have := Finset.mem_range.mp hr; omega⟩)
              (fun j hj => by
                have := Finset.mem_range.mp hj; congr 2; omega)
          rw [hrev]
          exact_mod_cast Finset.prod_range_add_one_eq_factorial m
  have hdet_lb : (1 / (6 * Real.exp 1)) ^ N ≤ ‖(ex5Mat N).det‖ := by
    rw [hdet_mat, heven_det, hodd_det, Finset.prod_range_succ _ m]
    have hlast : |s - ((m + 1 : ℕ) : ℝ)| = 1 / 2 := by
      dsimp only [s]; push_cast; norm_num
    rw [hlast]
    have hdiv_eq :
        ((∏ j ∈ Finset.range m, |s - ((j + 1 : ℕ) : ℝ)|) * (1 / 2) / s ^ (m + 1)) *
        ((∏ j ∈ Finset.range m, |s - ((j + 1 : ℕ) : ℝ)|) / s ^ m) =
        (∏ j ∈ Finset.range m, |s - ((j + 1 : ℕ) : ℝ)|) ^ 2 * (1 / 2) / s ^ N := by
      have hpow : s ^ (m + 1) * s ^ m = s ^ N := by rw [← pow_add]; congr 1; omega
      rw [← hpow]; ring
    rw [hdiv_eq]
    have hstep1 : ((m.factorial : ℝ) / 2 ^ m) ^ 2 * (1 / 2) / s ^ N ≤
        (∏ j ∈ Finset.range m, |s - ((j + 1 : ℕ) : ℝ)|) ^ 2 * (1 / 2) / s ^ N := by
      gcongr
    have hs_half : s = (N : ℝ) / 2 := by linarith
    have hsimp : ((m.factorial : ℝ) / 2 ^ m) ^ 2 * (1 / 2) / s ^ N =
        (m.factorial : ℝ) ^ 2 / (N : ℝ) ^ N := by
      have h2N : (2 : ℝ) ^ N = 2 ^ (2 * m) * 2 := by
        rw [show N = 2 * m + 1 from rfl, pow_succ]
      rw [hs_half, div_pow, div_pow, h2N, ← pow_mul, show m * 2 = 2 * m by ring]
      field_simp
    rw [hsimp] at hstep1
    refine le_trans ?_ hstep1
    by_cases hm0 : m = 0
    · subst hm0
      simp only [N, mul_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, one_pow,
        div_one]
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have : (1 : ℝ) ≤ 6 * Real.exp 1 := by linarith
      exact (div_le_one (by linarith)).mpr this
    · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hfact_lb : ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
        have h1 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
          Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
        rw [show Real.exp (m : ℝ) = Real.exp 1 ^ m by
          rw [← Real.exp_nat_mul]; simp] at h1
        rw [div_pow]
        have hfpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
        have hepos : (0 : ℝ) < Real.exp 1 ^ m := by positivity
        rw [div_le_iff₀ hepos]
        have := (div_le_iff₀ hfpos).mp h1
        linarith
      have hsq : ((m : ℝ) / Real.exp 1) ^ (2 * m) ≤ (m.factorial : ℝ) ^ 2 := by
        rw [show 2 * m = m * 2 by ring, pow_mul]
        gcongr
      have hratio : (1 : ℝ) / 3 ≤ (m : ℝ) / (N : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hNpos]
        dsimp only [N]; push_cast
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        linarith
      have hpow_lb : (1 / (3 * Real.exp 1)) ^ (2 * m) ≤
          ((m : ℝ) / Real.exp 1) ^ (2 * m) / (N : ℝ) ^ (2 * m) := by
        rw [← div_pow, div_div, show (m : ℝ) / (Real.exp 1 * (N : ℝ)) =
          ((m : ℝ) / (N : ℝ)) / Real.exp 1 by ring]
        rw [show 1 / (3 * Real.exp 1) = (1 / 3) / Real.exp 1 by ring]
        gcongr
      have hN_pow : (N : ℝ) ≤ 6 * Real.exp 1 * (2 : ℝ) ^ (2 * m) := by
        have h2m_all : ∀ t : ℕ, 2 * t + 1 ≤ 2 * 4 ^ t := by
          intro t
          induction t with
          | zero => decide
          | succ k ih =>
            have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
            have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
            calc 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
              _ ≤ 2 * 4 ^ k + 2 * 4 ^ k := by linarith
              _ ≤ 2 * 4 ^ (k + 1) := by linarith
        have h2m : 2 * m + 1 ≤ 2 * 4 ^ m := h2m_all m
        have hcast : (N : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * m) := by
          dsimp only [N]
          calc ((2 * m + 1 : ℕ) : ℝ) ≤ ((2 * 4 ^ m : ℕ) : ℝ) := by exact_mod_cast h2m
            _ = 2 * (2 : ℝ) ^ (2 * m) := by
                push_cast; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * m) by positivity]
      calc (1 / (6 * Real.exp 1)) ^ N
          = (1 / (6 * Real.exp 1)) ^ (2 * m) * (1 / (6 * Real.exp 1)) := by
              dsimp only [N]; rw [pow_succ]
        _ = (1 / (3 * Real.exp 1)) ^ (2 * m) * (1 / (6 * Real.exp 1 * (2 : ℝ) ^ (2 * m))) := by
              have h6 : (1 : ℝ) / (6 * Real.exp 1) = (1 / 2) * (1 / (3 * Real.exp 1)) := by ring
              rw [h6, mul_pow, one_div_pow]
              field_simp; norm_num
        _ ≤ (((m : ℝ) / Real.exp 1) ^ (2 * m) / (N : ℝ) ^ (2 * m)) * (1 / (N : ℝ)) := by
              gcongr
        _ = ((m : ℝ) / Real.exp 1) ^ (2 * m) / (N : ℝ) ^ N := by
              dsimp only [N]; rw [pow_succ]; ring
        _ ≤ (m.factorial : ℝ) ^ 2 / (N : ℝ) ^ N := by gcongr
  have hdet_pos : 0 < ‖(ex5Mat N).det‖ :=
    lt_of_lt_of_le (pow_pos (by positivity) N) hdet_lb
  have hlog_lb : -Real.log (6 * Real.exp 1) ≤ Real.log ‖(ex5Mat N).det‖ / (N : ℝ) := by
    have hlog := Real.log_le_log (by positivity) hdet_lb
    rw [Real.log_pow, one_div, Real.log_inv] at hlog
    rw [le_div_iff₀ hNpos]
    linarith
  exact ⟨hodd_det, heven_det, hdet_pos, hlog_lb⟩

end OMA_P_2611_09301_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09301_c2.main :=
  ⟨OMA_P_2611_09301_c2.part1,
   ⟨OMA_P_2611_09301_c2.part2_transfer,
    OMA_P_2611_09301_c2.part2_gen_offdiag,
    OMA_P_2611_09301_c2.part2_rotation,
    OMA_P_2611_09301_c2.part2_normality⟩,
   OMA_P_2611_09301_c2.part3,
   OMA_P_2611_09301_c2.part4,
   OMA_P_2611_09301_c2.part5,
   OMA_P_2611_09301_c2.part6,
   ⟨OMA_P_2611_09301_c2.part7_scale,
    OMA_P_2611_09301_c2.part7_lommel,
    OMA_P_2611_09301_c2.part7_sym⟩,
   ⟨OMA_P_2611_09301_c2.ex5_block_charpoly,
    fun m => ⟨OMA_P_2611_09301_c2.ex5_odd_even_charpoly m,
      ⟨(OMA.S_arxiv_2611_09301_c2.ex5Even (2 * m)).charpoly, by
        rw [OMA_P_2611_09301_c2.ex5_block_charpoly,
          OMA_P_2611_09301_c2.ex5_odd_even_charpoly, mul_comm]⟩⟩,
    OMA_P_2611_09301_c2.ex5_odd_size_det⟩⟩
