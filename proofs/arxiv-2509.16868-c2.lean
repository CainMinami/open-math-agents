import OMAStatements.S_arxiv_2509_16868_c2
import Mathlib

/-
Idea. Expanding the tridiagonal determinant gives D_(n+2)(c) = c_0 (1-t) D_(n+1)(c') + t D_n(c''). After t = -s and
removal of a global sign this is E = a (1+s) A + s B with a > 0. The 2 by 2 minor inequalities
A_k B_k ≥ A_(k+1) B_(k-1) and A_k B_(k-1) ≥ A_(k-1) B_k pass from (A, B) to (E, A), and their product
gives log-concavity of E.
-/

namespace P16868
open OMA.S_arxiv_2509_16868_c2 Polynomial Matrix

private def E : ℕ → (ℕ → ℤ) → ℤ → ℤ
  | 0, _, k => if k = 0 then 1 else 0
  | 1, c, k => |c 0| * ((if k = 0 then 1 else 0) + (if k - 1 = 0 then 1 else 0))
  | n + 2, c, k => |c 0| * (E (n + 1) (fun i => c (i + 1)) k + E (n + 1) (fun i => c (i + 1)) (k - 1))
      + E n (fun i => c (i + 2)) (k - 1)

private structure Good (n : ℕ) (A : ℤ → ℤ) : Prop where
  pos : ∀ k : ℤ, 0 ≤ k → k ≤ n → 0 < A k
  zer : ∀ k : ℤ, k < 0 ∨ (n : ℤ) < k → A k = 0
  sym : ∀ k : ℤ, A (n - k) = A k
  uni : ∀ k : ℤ, 2 * k + 1 ≤ n → A k ≤ A (k + 1)
  lc : ∀ k : ℤ, A (k - 1) * A (k + 1) ≤ A k ^ 2

private structure Lace (A B : ℤ → ℤ) : Prop where
  l1 : ∀ k : ℤ, A (k + 1) * B (k - 1) ≤ A k * B k
  l2 : ∀ k : ℤ, A (k - 1) * B k ≤ A k * B (k - 1)

private lemma Good.nn {n : ℕ} {A : ℤ → ℤ} (h : Good n A) (k : ℤ) : 0 ≤ A k := by
  by_cases h1 : 0 ≤ k ∧ k ≤ n
  · exact (h.pos k h1.1 h1.2).le
  · rw [h.zer k (by omega)]

private lemma lcOf {n : ℕ} {F A : ℤ → ℤ} (hA : Good n A) (hl : Lace F A)
    (hz : ∀ k : ℤ, k < 0 ∨ (n : ℤ) + 1 < k → F k = 0) (hn : ∀ k, 0 ≤ F k) (k : ℤ) :
    F (k - 1) * F (k + 1) ≤ F k ^ 2 := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · have p1 := hA.pos k (by omega) h.2
    have p2 := hA.pos (k - 1) (by omega) (by omega)
    have h1 := hl.l1 k
    have h2 := hl.l2 k
    have h3 := mul_le_mul h1 h2 (mul_nonneg (hn _) p1.le) (mul_nonneg (hn _) p1.le)
    have hp : 0 < A k * A (k - 1) := mul_pos p1 p2
    refine le_of_mul_le_mul_right ?_ hp
    nlinarith [h3]
  · have : F (k - 1) * F (k + 1) = 0 := by
      rcases (by omega : k - 1 < 0 ∨ (n : ℤ) + 1 < k + 1) with h | h
      · rw [hz _ (Or.inl h), zero_mul]
      · rw [hz _ (Or.inr h), mul_zero]
    rw [this]; positivity

private lemma step {n : ℕ} {A B : ℤ → ℤ} (a : ℤ) (ha : 0 < a) (hA : Good (n + 1) A) (hB : Good n B)
    (hl : Lace A B) :
    Good (n + 2) (fun k => a * (A k + A (k - 1)) + B (k - 1)) ∧
      Lace (fun k => a * (A k + A (k - 1)) + B (k - 1)) A := by
  have hL : Lace (fun k => a * (A k + A (k - 1)) + B (k - 1)) A := by
    constructor
    · intro k
      have h1 := hA.lc k
      have h2 := hl.l2 k
      have h3 := mul_le_mul_of_nonneg_left h1 ha.le
      simp only [add_sub_cancel_right]
      nlinarith
    · intro k
      have h1 := hA.lc (k - 1)
      have h2 := hl.l1 (k - 1)
      have h3 := mul_le_mul_of_nonneg_left h1 ha.le
      simp only [sub_add_cancel] at *
      nlinarith
  have hnn : ∀ k, 0 ≤ a * (A k + A (k - 1)) + B (k - 1) := fun k =>
    add_nonneg (mul_nonneg ha.le (add_nonneg (hA.nn _) (hA.nn _))) (hB.nn _)
  have hz : ∀ k : ℤ, k < 0 ∨ ((n + 1 : ℕ) : ℤ) + 1 < k → a * (A k + A (k - 1)) + B (k - 1) = 0 := by
    intro k hk
    rw [hA.zer k (by push_cast at *; omega), hA.zer (k - 1) (by push_cast at *; omega),
      hB.zer (k - 1) (by push_cast at *; omega)]
    ring
  refine ⟨⟨?_, fun k hk => hz k (by push_cast at *; omega), ?_, ?_, lcOf hA hL hz hnn⟩, hL⟩
  · intro k h0 h1
    have : 0 < A k + A (k - 1) := by
      by_cases h : k = 0
      · exact add_pos_of_pos_of_nonneg (hA.pos k h0 (by push_cast at *; omega)) (hA.nn _)
      · exact add_pos_of_nonneg_of_pos (hA.nn _)
          (hA.pos (k - 1) (by omega) (by push_cast at *; omega))
    exact add_pos_of_pos_of_nonneg (mul_pos ha this) (hB.nn _)
  · intro k
    have h1 := hA.sym (k - 1)
    have h2 := hA.sym k
    have h3 := hB.sym (k - 1)
    have e1 : ((n + 1 : ℕ) : ℤ) - (k - 1) = ((n + 2 : ℕ) : ℤ) - k := by push_cast; ring
    have e2 : ((n + 1 : ℕ) : ℤ) - k = ((n + 2 : ℕ) : ℤ) - k - 1 := by push_cast; ring
    have e3 : (n : ℤ) - (k - 1) = ((n + 2 : ℕ) : ℤ) - k - 1 := by push_cast; ring
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
    rw [h1, h2, h3]; ring
  · intro k hk
    push_cast at hk
    have h1 : A (k - 1) ≤ A k := by
      have := hA.uni (k - 1) (by push_cast; omega)
      rwa [sub_add_cancel] at this
    have h2 : A (k - 1) ≤ A (k + 1) := by
      by_cases h : 2 * k + 1 ≤ (n : ℤ) + 1
      · exact h1.trans (hA.uni k (by push_cast; omega))
      · have := hA.sym (k - 1)
        rw [show ((n + 1 : ℕ) : ℤ) - (k - 1) = k + 1 by push_cast; omega] at this
        exact this.ge
    have h3 : B (k - 1) ≤ B k := by
      have := hB.uni (k - 1) (by omega)
      rwa [sub_add_cancel] at this
    simp only [add_sub_cancel_right]
    nlinarith

private lemma g0 (c : ℕ → ℤ) : Good 0 (E 0 c) := by
  constructor
  · intro k h0 h1
    have : k = 0 := by push_cast at h1; omega
    simp [E, this]
  · intro k hk
    have : k ≠ 0 := by push_cast at hk; omega
    simp [E, this]
  · intro k; simp [E]
  · intro k hk
    have : k ≠ 0 := by push_cast at hk; omega
    simp only [E, if_neg this]; split_ifs <;> simp
  · intro k
    simp only [E]
    split_ifs <;> first | omega | norm_num

private lemma g1 (c : ℕ → ℤ) (h : c 0 ≠ 0) : Good 1 (E 1 c) ∧ Lace (E 1 c) (E 0 c) := by
  have ha : 0 < |c 0| := abs_pos.2 h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro k h0 h1
    have : k = 0 ∨ k = 1 := by push_cast at h1; omega
    rcases this with rfl | rfl <;> simpa [E] using h
  · intro k hk
    have h1 : k ≠ 0 := by push_cast at hk; omega
    have h2 : k - 1 ≠ 0 := by push_cast at hk; omega
    simp [E, h1, h2]
  · intro k
    simp only [E]; push_cast
    split_ifs <;> first | omega | rfl
  · intro k hk
    simp only [E]; push_cast at hk
    split_ifs <;> first | omega | simp
  all_goals
    intro k
    simp only [E]
    split_ifs <;> first | omega | (simp; try positivity)

private lemma good : ∀ (n : ℕ) (c : ℕ → ℤ), (∀ i < n + 1, c i ≠ 0) →
    Good (n + 1) (E (n + 1) c) ∧ Lace (E (n + 1) c) (E n (fun i => c (i + 1))) ∧
      Good n (E n (fun i => c (i + 1))) := by
  intro n
  induction n with
  | zero =>
    intro c h
    exact ⟨(g1 c (h 0 (by omega))).1, (g1 c (h 0 (by omega))).2, g0 _⟩
  | succ n ih =>
    intro c h
    obtain ⟨h1, h2, h3⟩ := ih (fun i => c (i + 1)) (fun i hi => h (i + 1) (by omega))
    have := step |c 0| (abs_pos.2 (h 0 (by omega))) h1 h3 h2
    exact ⟨this.1, this.2, h1⟩

/-- the matrix of the determinant -/
private noncomputable def T (n : ℕ) (c : ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ[X] :=
  (seifert n c).map (C : ℤ → ℤ[X]) - (X : ℤ[X]) • ((seifert n c).map (C : ℤ → ℤ[X]))ᵀ

private lemma T_apply (n : ℕ) (c : ℕ → ℤ) (i j : Fin n) : T n c i j =
    if (i : ℕ) = j then C (c i) * (1 - X) else if (j : ℕ) = i + 1 then 1
      else if (i : ℕ) = j + 1 then -X else 0 := by
  simp only [T, seifert, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul, Fin.ext_iff]
  by_cases h : (i : ℕ) = j
  · have h' : i = j := Fin.ext h
    subst h'; simp; ring
  · have h' : ¬ (j : ℕ) = i := fun t => h t.symm
    by_cases h1 : (j : ℕ) = i + 1
    · have h2 : ¬ ((i : ℕ) = j + 1) := by omega
      simp only [if_neg h, if_neg h', if_pos h1, if_neg h2]; simp
    · by_cases h2 : (i : ℕ) = j + 1
      · simp only [if_neg h, if_neg h', if_neg h1, if_pos h2]; simp
      · simp only [if_neg h, if_neg h', if_neg h1, if_neg h2]; simp

private lemma rec2 (n : ℕ) (c : ℕ → ℤ) : (T (n + 2) c).det =
    C (c 0) * (1 - X) * (T (n + 1) (fun i => c (i + 1))).det
      + X * (T n (fun i => c (i + 2))).det := by
  have s1 : (T (n + 2) c).submatrix Fin.succ (Fin.succAbove 0) = T (n + 1) (fun i => c (i + 1)) := by
    ext1 i j
    simp only [Matrix.submatrix_apply, T_apply, Fin.zero_succAbove, Fin.val_succ]
    simp only [Nat.add_right_cancel_iff]
  have s2 : ((T (n + 2) c).submatrix Fin.succ (Fin.succAbove 1)).det
      = -X * (T n (fun i => c (i + 2))).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
    · have : (((T (n + 2) c).submatrix Fin.succ (Fin.succAbove 1)).submatrix (Fin.succAbove 0) Fin.succ)
          = T n (fun i => c (i + 2)) := by
        ext1 i j
        have e : (Fin.succAbove (1 : Fin (n + 2)) j.succ) = j.succ.succ := by
          rw [← Fin.succ_zero_eq_one, Fin.succ_succAbove_succ, Fin.zero_succAbove]
        simp only [Matrix.submatrix_apply, T_apply, Fin.zero_succAbove, e, Fin.val_succ]
        simp only [Nat.add_right_cancel_iff]
      rw [this]
      simp [T_apply]
    · intro i _
      have : ((T (n + 2) c).submatrix Fin.succ (Fin.succAbove 1)) i.succ 0 = 0 := by
        simp [T_apply]
      rw [this]; ring
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · rw [s1, Fin.succ_zero_eq_one, s2]
    simp [T_apply]
  · intro j _
    have : T (n + 2) c 0 j.succ.succ = 0 := by simp [T_apply]
    rw [this]; ring

private lemma coefs : ∀ (n : ℕ) (c : ℕ → ℤ), (∀ i < n, c i ≠ 0) →
    (∀ i, i + 1 < n → c i * c (i + 1) < 0) →
    ∀ k : ℕ, (T n c).det.coeff k = (∏ i ∈ Finset.range n, (c i).sign) * (-1) ^ k * E n c k := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro c _ _ k
    rw [Matrix.det_fin_zero, Polynomial.coeff_one]
    by_cases h : k = 0 <;> simp [E, h]
  | one =>
    intro c h0 _ k
    have hs : (c 0).sign * |c 0| = c 0 := Int.sign_mul_abs _
    rw [Matrix.det_fin_one, T_apply]
    simp only [if_true, Finset.prod_range_one, E, Fin.val_zero]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
    rcases k with _ | _ | k
    · simp [hs]
    · simp [hs]
    · have h1 : ((k + 1 + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have h2 : ((k + 1 + 1 : ℕ) : ℤ) - 1 ≠ 0 := by omega
      rw [if_neg h1, if_neg h2]; simp
  | more n ih1 ih2 =>
    intro c h0 h1 k
    have i2 := ih2 (fun i => c (i + 1)) (fun i hi => h0 (i + 1) (by omega))
      (fun i hi => h1 (i + 1) (by omega))
    have i1 := ih1 (fun i => c (i + 2)) (fun i hi => h0 (i + 2) (by omega))
      (fun i hi => h1 (i + 2) (by omega))
    have hs : (c 0).sign * |c 0| = c 0 := Int.sign_mul_abs _
    have hs2 : (c 0).sign * (c 1).sign = -1 := by
      rw [← Int.sign_mul]; exact Int.sign_eq_neg_one_of_neg (h1 0 (by omega))
    have p1 : ∏ i ∈ Finset.range (n + 2), (c i).sign
        = (∏ i ∈ Finset.range (n + 1), (c (i + 1)).sign) * (c 0).sign := Finset.prod_range_succ' _ _
    have p2 : ∏ i ∈ Finset.range (n + 1), (c (i + 1)).sign
        = (∏ i ∈ Finset.range n, (c (i + 2)).sign) * (c 1).sign := Finset.prod_range_succ' _ _
    have p3 : ∏ i ∈ Finset.range (n + 2), (c i).sign = -∏ i ∈ Finset.range n, (c (i + 2)).sign := by
      rw [p1, p2]; linear_combination (∏ i ∈ Finset.range n, (c (i + 2)).sign) * hs2
    have hneg : ∀ (m : ℕ) (d : ℕ → ℤ), (∀ i < m, d i ≠ 0) → E m d (-1) = 0 := by
      intro m d hd
      rcases m with _ | m
      · simp [E]
      · exact (good m d hd).1.zer _ (Or.inl (by norm_num))
    rw [rec2, show C (c 0) * (1 - X) * (T (n + 1) (fun i => c (i + 1))).det
      + X * (T n (fun i => c (i + 2))).det = C (c 0) * (T (n + 1) (fun i => c (i + 1))).det
      + X * ((T n (fun i => c (i + 2))).det - C (c 0) * (T (n + 1) (fun i => c (i + 1))).det) by ring]
    rcases k with _ | k
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.mul_coeff_zero, i2, p1]
      simp only [E, Nat.cast_zero, zero_sub, Polynomial.coeff_X_zero, zero_mul, pow_zero, mul_one]
      rw [hneg _ _ (fun i hi => h0 (i + 1) (by omega)), hneg _ _ (fun i hi => h0 (i + 2) (by omega))]
      linear_combination -(∏ i ∈ Finset.range (n + 1), (c (i + 1)).sign)
        * E (n + 1) (fun i => c (i + 1)) 0 * hs
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, i2, i2, i1]
      have e : ((k + 1 : ℕ) : ℤ) - 1 = k := by push_cast; ring
      simp only [E]
      rw [e, mul_add, mul_assoc _ _ (E n _ _), p3, ← neg_neg (∏ i ∈ Finset.range n, _), ← p3, p1]
      simp only [pow_succ]
      linear_combination (∏ i ∈ Finset.range (n + 1), (c (i + 1)).sign) * (-1) ^ k
        * (E (n + 1) (fun i => c (i + 1)) ((k + 1 : ℕ) : ℤ) + E (n + 1) (fun i => c (i + 1)) k) * hs

end P16868

open OMA.S_arxiv_2509_16868_c2 P16868 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_16868_c2.main := by
  intro n c h0 h1 a
  have hc : ∀ k : ℕ, a k = (∏ i ∈ Finset.range n, (c i).sign) * (-1) ^ k * E n c k :=
    coefs n c h0 h1
  have hg : Good n (E n c) := by
    rcases n with _ | n
    · exact g0 c
    · exact (good n c h0).1
  have hu : |∏ i ∈ Finset.range n, (c i).sign| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun i hi => by
      have := h0 i (Finset.mem_range.1 hi)
      rw [← Int.natCast_natAbs, Int.natAbs_sign_of_ne_zero this]; rfl
  have hs : (∏ i ∈ Finset.range n, (c i).sign) ^ 2 = 1 := by rw [← sq_abs, hu]; norm_num
  have ha : ∀ k : ℕ, |a k| = E n c k := by
    intro k
    rw [hc, abs_mul, abs_mul, hu, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (hg.nn _)]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [← abs_pos, ha]
    constructor
    · intro h; by_contra hk
      rw [hg.zer k (Or.inr (by omega))] at h; exact lt_irrefl _ h
    · intro h; exact hg.pos k (by omega) (by omega)
  · intro k hk
    have p := mul_pos (hg.pos k (by omega) (by omega)) (hg.pos (k + 1 : ℕ) (by omega) (by omega))
    have e : ((-1 : ℤ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have : a k * a (k + 1) = -(E n c k * E n c (k + 1 : ℕ)) := by
      rw [hc, hc, pow_succ]
      linear_combination (-(E n c k * E n c (k + 1 : ℕ))) * (((-1 : ℤ) ^ k) ^ 2 * hs + e)
    rw [this]; linarith
  · intro k hk
    rw [ha, ha, Nat.cast_sub hk]; exact hg.sym k
  · intro k hk
    rw [ha, ha]; push_cast; exact hg.uni k (by omega)
  · intro k
    rw [ha, ha, ha]
    have := hg.lc (k + 1)
    rw [add_sub_cancel_right, show (k : ℤ) + 1 + 1 = k + 2 by ring] at this
    push_cast; exact this
