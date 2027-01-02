import OMAStatements.S_mo_368623_c2

open OMA.S_mo_368623_c2
open scoped Matrix.Norms.Operator

private theorem stable {d : ℕ} (A : M d) :
    ∃ (k : ℕ) (B : M d), A ^ (k+1) * B = A ^ k := by
  classical
  let V (k : ℕ) := LinearMap.range (LinearMap.mulLeft ℝ (A ^ k))
  have ex : ∃ r : ℕ, ∃ k, Module.finrank ℝ (V k) = r :=
    ⟨_, 0, rfl⟩
  obtain ⟨k, hk⟩ := Nat.find_spec ex
  have sub : V (k+1) ≤ V k := by
    rintro _ ⟨X, rfl⟩
    refine ⟨A * X, ?_⟩
    change A ^ k * (A * X) = A ^ (k+1) * X
    rw [pow_succ, mul_assoc]
  have eq := Submodule.eq_of_le_of_finrank_le sub
    (hk.le.trans (Nat.find_min' ex ⟨k+1, rfl⟩))
  have h : A ^ k ∈ V (k+1) := by
    rw [eq]
    exact ⟨1, mul_one _⟩
  exact ⟨k, h⟩

private theorem bound {d : ℕ} (N : M d → ℝ) (hz : N 0 = 0)
    (hp : ∀ X, X ≠ 0 → 0 < N X) (hm : ∀ X Y, N (X * Y) ≤ N X * N Y)
    (A : M d) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ n m : ℕ, 0 < n → n < m →
      root (N (A ^ m)) m ≤ c * root (N (A ^ n)) n := by
  have nn (X) : 0 ≤ N X := by
    by_cases h : X = 0
    · simp [h, hz]
    exact (hp X h).le
  have up (X : M d) (n : ℕ) (hn : 0 < n) : N (X ^ n) ≤ N X ^ n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ i _ ih =>
      rw [pow_succ, pow_succ]
      exact (hm _ _).trans (mul_le_mul_of_nonneg_right ih (nn X))
  obtain ⟨k, B, hb⟩ := stable A
  let r (n : ℕ) := root (N (A ^ n)) n
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.range (k+1))
    (fun i => (r i)⁻¹) (by simp)
  let D := max (max 1 (N B)) (r j)⁻¹
  have hd : 1 ≤ D := le_max_of_le_left (le_max_left _ _)
  have hd0 : 0 ≤ D := zero_le_one.trans hd
  have low (n : ℕ) (hn : 0 < n) (ha : A ^ n ≠ 0) : 1 ≤ D * r n := by
    have hr : 0 < r n := Real.rpow_pos_of_pos (hp _ ha) _
    by_cases h : n ≤ k
    · rw [mul_comm, ← div_le_iff₀' hr, one_div]
      exact (hj n (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    have hx : A ^ k ≠ 0 := by
      intro e
      apply ha
      rw [← Nat.add_sub_of_le (show k ≤ n by omega), pow_add, e, zero_mul]
    have ident (i : ℕ) : A ^ i * A ^ k * B ^ i = A ^ k := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, pow_succ' B, mul_assoc (A ^ i), ← pow_succ' A k,
          ← mul_assoc, mul_assoc (A ^ i) _ B, hb]
        exact ih
    have pos := hp _ hx
    have t : 1 ≤ N (A ^ n) * D ^ n := by
      apply le_of_mul_le_mul_left _ pos
      calc
        N (A ^ k) * 1 = N (A ^ n * A ^ k * B ^ n) := by rw [ident, mul_one]
        _ ≤ N (A ^ n * A ^ k) * N (B ^ n) := hm _ _
        _ ≤ (N (A ^ n) * N (A ^ k)) * D ^ n :=
          mul_le_mul (hm _ _) ((up B n hn).trans
            (pow_le_pow_left₀ (nn B) (le_max_of_le_left (le_max_right _ _)) n))
            (nn _) (mul_nonneg (nn _) (nn _))
        _ = _ := by ring
    apply le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg hd0 hr.le)
    rw [one_pow, mul_pow, mul_comm]
    unfold r root
    rwa [one_div, Real.rpow_inv_natCast_pow (nn _) hn.ne']
  let U := max 1 (N A)
  have hu : 1 ≤ U := le_max_left _ _
  refine ⟨U * D, one_le_mul_of_one_le_of_one_le hu hd, ?_⟩
  intro n m hn hnm
  have hmp : 0 < m := by omega
  by_cases ha : A ^ n = 0
  · have e : A ^ m = 0 := by
      rw [← Nat.add_sub_of_le hnm.le, pow_add, ha, zero_mul]
    simp [root, ha, e, hz, Real.zero_rpow, hn.ne', hmp.ne']
  calc
    _ ≤ root (N A ^ m) m := Real.rpow_le_rpow (nn _) (up A m hmp) (by positivity)
    _ = N A := by unfold root; rw [one_div, Real.pow_rpow_inv_natCast (nn _) hmp.ne']
    _ ≤ U := le_max_right _ _
    _ ≤ U * D * r n := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right (zero_le_one.trans hu) (low n hn ha)

private theorem jump {C : ℝ} (A : M 2) (hs : A ^ 2 = 1)
    (he : C ^ 3 < A 0 1) : Jump C A := by
  let v : Fin 2 → ℝ := ![0, 1]
  have hv : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    fin_cases i <;> simp [v]
  have h : C ^ 3 < ‖A‖ := by
    calc
      _ < A 0 1 := he
      _ ≤ ‖(A.mulVec v) 0‖ := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v, Real.norm_eq_abs, le_abs_self]
      _ ≤ ‖A.mulVec v‖ := norm_le_pi_norm _ _
      _ ≤ ‖A‖ * ‖v‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ‖A‖ := mul_le_of_le_one_right (norm_nonneg _) hv
  unfold Jump root
  rw [pow_succ A 2, hs, one_mul, norm_one, Real.one_rpow, mul_one, one_div]
  apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
  rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) (by decide : (3 : ℕ) ≠ 0)]

theorem OMA.solution : type_of% @OMA.S_mo_368623_c2.main := by
  constructor
  · intro d N hz hp hm
    exact Classical.skolem.mp (fun A => bound N hz hp hm A)
  intro C hc
  let t := C ^ 3 + 1
  have ht : 0 < t := by unfold t; positivity
  have he : C ^ 3 < t := lt_add_one _
  constructor
  · refine ⟨!![0, t; t⁻¹, 0], ?_, jump (C := C) _ ?_ he⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp <;> positivity
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, ht.ne']
  · refine ⟨!![1, t; 0, -1], ⟨1, 1, ?_⟩, ⟨0, 1, ht⟩, jump (C := C) _ ?_ he⟩
    · simp
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
