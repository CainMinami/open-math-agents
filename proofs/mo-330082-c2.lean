import OMAStatements.S_mo_330082_c2

open Polynomial Matrix OMA.S_mo_330082_c2
namespace MarkedInvolutions

private lemma step (i j : ℕ) : B (i+1) j = B i j + j * B i (j-1) := by rw [B]

private lemma empty (i : ℕ) : B i 0 = 1 := by
  induction i with
  | zero => simp [B, I]
  | succ i ih => simp [B, ih]

private lemma movePoint (i j : ℕ) :
    B i (j+1) = B (i+1) j + i * B (i-1) j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => norm_num [B, I]
    | succ j => simp [B, I, Nat.cast_add, Nat.cast_mul]
  | succ i ih =>
    rw [step i (j+1), step (i+1) j]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    cases j with
    | zero =>
      have h := ih 0
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul, empty] at h ⊢
      linear_combination h
    | succ j =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      cases i with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero] at ih ⊢
        linear_combination ih (j+1) + (j+1 : ℚ) * ih j
      | succ i =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at ih ⊢
        have hs := step i (j+1)
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hs
        linear_combination ih (j+1) + (j+1 : ℚ) * ih j - (i+1 : ℚ) * hs

private lemma col (j i : ℕ) : (P j).eval (i+1 : ℚ) = B i j := by
  induction j using Nat.twoStepInduction generalizing i with
  | zero => simp [P, empty]
  | one =>
    induction i with
    | zero => simp [P, B, I]
    | succ i ih =>
      simp [P] at ih
      simp [P, B, empty, ← ih]
  | more j h₀ h₁ =>
    rw [P, eval_add, eval_add, eval_mul, eval_comp, eval_mul, eval_C, h₀, h₁,
      movePoint i (j+1), step i (j+1)]
    cases i with
    | zero => simp
    | succ i =>
      simp only [eval_sub, eval_X, eval_one, add_sub_cancel_right, Nat.cast_add,
        Nat.cast_one, Nat.add_sub_cancel, h₁]
      ring

private noncomputable def moment (j : ℕ) : ℚ[X] →ₗ[ℚ] ℚ :=
  lsum fun k => (I (k+j) : ℚ) • LinearMap.id

private lemma shift (j : ℕ) (p : ℚ[X]) :
    moment j (X*p) = moment (j+1) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | monomial k a =>
    rw [mul_comm, ← monomial_one_one_eq_X, monomial_mul_monomial]
    simp [moment, lsum_apply, sum_monomial_index, show k+1+j = k+(j+1) by omega]

private lemma moment_one (j : ℕ) : moment j 1 = I j := by
  rw [moment, lsum_apply, sum_over_range' _ (fun _ => map_zero _) 1 (by simp)]
  simp

private lemma row (i j : ℕ) : moment j (R i) = B i j := by
  induction i using Nat.twoStepInduction generalizing j with
  | zero => simp [R, moment_one, B]
  | one =>
    rw [R, ← mul_one (X : ℚ[X]), shift, show B 1 j = B 0 (j+1) by simpa using (movePoint 0 j).symm]
    simp [moment_one, B]
  | more i h₀ h₁ =>
    rw [R, map_sub, shift, ← smul_eq_C_mul, map_smul, h₀, h₁, movePoint (i+1) j]
    simp [smul_eq_mul]

private lemma degrees (k : ℕ) :
    (R k).Monic ∧ (R k).natDegree = k ∧ (P k).Monic ∧ (P k).natDegree = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [R, P]
  | one => simp [R, P]
  | more k h₀ h₁ =>
    obtain ⟨_, r₀, _, p₀⟩ := h₀
    obtain ⟨mr, r₁, mp, p₁⟩ := h₁
    have dr : (X * R (k+1)).natDegree = k+2 := by
      rw [natDegree_mul X_ne_zero mr.ne_zero, natDegree_X, r₁]; omega
    have lr : (C (k+1 : ℚ) * R k).natDegree < (X * R (k+1)).natDegree := by
      rw [dr]
      exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)
    have mx : (X-1 : ℚ[X]).Monic := by simpa using monic_X_sub_C (1 : ℚ)
    have dx : (X-1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℚ)
    have mc := mp.comp mx (by omega)
    let q := (X-1) * (P (k+1)).comp (X-1)
    have dq : q.natDegree = k+2 := by
      unfold q
      rw [natDegree_mul mx.ne_zero mc.ne_zero, natDegree_comp, dx, p₁, mul_one]
      omega
    have lq : (P (k+1)).natDegree < q.natDegree := by omega
    have mq := (mx.mul mc).add_of_right (degree_lt_degree lq)
    have dp : (P (k+1) + q).natDegree = k+2 :=
      (natDegree_add_eq_right_of_natDegree_lt lq).trans dq
    have lp : (C (k+1 : ℚ) * P k).natDegree < (P (k+1) + q).natDegree := by
      rw [dp]
      exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)
    rw [R, P]
    exact ⟨(monic_X.mul mr).sub_of_left (degree_lt_degree lr),
      (natDegree_sub_eq_left_of_natDegree_lt lr).trans dr,
      mq.add_of_left (degree_lt_degree lp),
      (natDegree_add_eq_left_of_natDegree_lt lp).trans dp⟩

private lemma unitDet (f : ℕ → ℚ[X]) (n : ℕ)
    (hf : ∀ k, (f k).Monic ∧ (f k).natDegree = k) : (rows f n).det = 1 := by
  have ht : (rows f n).IsLowerTriangular := by
    intro i j hij
    apply coeff_eq_zero_of_natDegree_lt
    rw [(hf i.val).2]
    exact hij
  rw [det_of_isLowerTriangular _ ht]
  apply Finset.prod_eq_one
  intro i _
  have h := (hf i.val).1.coeff_natDegree
  rw [(hf i.val).2] at h
  exact h

private lemma left (n : ℕ) : rows R n * H n = marked n := by
  ext i j
  change (rows R n * H n) i j = B i.val j.val
  rw [mul_apply, ← row, moment, lsum_apply,
    sum_over_range' _ (fun _ => map_zero _) (n+1) (by rw [(degrees i.val).2.1]; exact i.isLt),
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp [rows, H, mul_comm]

private lemma right (n : ℕ) : V n * (rows P n).transpose = marked n := by
  ext i j
  change (V n * (rows P n).transpose) i j = B i.val j.val
  rw [mul_apply, ← col, eval_eq_sum_range' (n := n+1)
    (by rw [(degrees j.val).2.2.2]; exact j.isLt), ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp [rows, V, mul_comm]

end MarkedInvolutions

open MarkedInvolutions

theorem OMA.solution : type_of% @OMA.S_mo_330082_c2.main := by
  refine ⟨degrees, fun n => ⟨left n, right n, ?_⟩⟩
  have h := congrArg Matrix.det ((left n).trans (right n).symm)
  rw [det_mul, det_mul, det_transpose,
    unitDet R n (fun k => ⟨(degrees k).1, (degrees k).2.1⟩),
    unitDet P n (fun k => (degrees k).2.2), one_mul, mul_one] at h
  exact h
