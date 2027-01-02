import OMAStatements.S_oeis_a126127

-- Problem: A126127: Inverse square of A061554.
-- Credit: @ceejcake

/-! M is the Riordan array (1/(1-x-x^2 c(x^2)), x c(x^2)); its inverse Mi is the Riordan array
((1-x)/(1+x^2), x/(1+x^2)), with Mi(n+1,k) = Mi(n,k-1) - Mi(n-1,k). Since M(n,k) is the binomial
(n, floor((n+k+1)/2)), we have M(n+1,k) = M(n,k-1) + M(n,k+1), and Mi * M = 1 follows by induction on
the row. Let H B be the bivariate g.f. of Mi * B. The recurrence of Mi gives
(1+x^2) H B = 1 - x + x H (B shifted up by one row) whenever row 0 of B is row 0 of the identity.
Applying this to Mi and to Mi shifted down by one row yields
(1-xy+3x^2-x^3y+x^4) H Mi = (1-x)(1-x+x^2), so P = Mi * Mi is the coefficient array of the
conjectured g.f., and P = M^(-2) on every leading block. -/

namespace A126127Aux

open OMA.S_oeis_a126127 MvPowerSeries

/-- The inverse of A061554 (a signed A046854). -/
def Mi : ℕ → ℕ → ℚ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => (if k = 0 then 0 else Mi n (k - 1)) - Mi (n - 1) k

theorem Mi_eq_zero (n k : ℕ) (h : n < k) : Mi n k = 0 := by
  fun_induction Mi n k <;> grind

/-- Row n of Mi times the array B. -/
def mul (B : ℕ → ℕ → ℚ) (n k : ℕ) : ℚ := ∑ j ∈ Finset.range (n + 1), Mi n j * B j k

theorem mul_ext (B : ℕ → ℕ → ℚ) (n k N : ℕ) (h : n < N) :
    ∑ j ∈ Finset.range N, Mi n j * B j k = mul B n k :=
  .symm <| Finset.sum_subset (Finset.range_mono h) fun j _ hj => by
    rw [Mi_eq_zero n j (by simpa using hj), zero_mul]

theorem mul_two (B : ℕ → ℕ → ℚ) (n k : ℕ) :
    mul B (n + 2) k + mul B n k = mul (fun j => B (j + 1)) (n + 1) k := by
  rw [← mul_ext B n k (n + 3) (by omega), mul, mul, ← Finset.sum_add_distrib, Finset.sum_range_succ']
  simp [Mi.eq_2 _ (n + 1), sub_mul]

theorem M_eq (n k : ℕ) : M n k = n.choose ((n + k + 1) / 2) := by
  unfold M
  split_ifs
  · rw [Nat.choose_symm_of_eq_add (show n = (n - k) / 2 + (n + k + 1) / 2 by omega)]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem M_rec (n k : ℕ) : M (n + 1) k = M n (k - 1) + M n (k + 1) := by
  have e : n.choose ((n + (k - 1) + 1) / 2) = n.choose ((n + k) / 2) := by
    cases k
    exacts [Nat.choose_symm_of_eq_add (by omega), rfl]
  rw [M_eq, M_eq, M_eq, e, ← Nat.cast_add,
    show (n + 1 + k + 1) / 2 = (n + k) / 2 + 1 by omega,
    show (n + (k + 1) + 1) / 2 = (n + k) / 2 + 1 by omega, ← Nat.choose_succ_succ']

theorem MiM : ∀ n k, mul M n k = if n = k then 1 else 0
  | 0, k => by cases k <;> simp [mul, Mi, M]
  | 1, k => by rcases k with _ | _ | k <;> simp [mul, Finset.sum_range_succ, Mi, M]
  | n + 2, k => by
    have h : mul (fun j => M (j + 1)) (n + 1) k = mul M (n + 1) (k - 1) + mul M (n + 1) (k + 1) := by
      simp only [mul, M_rec, mul_add, Finset.sum_add_distrib]
    rw [eq_sub_of_add_eq (mul_two M n k), h, MiM, MiM, MiM]
    split_ifs <;> first | omega | norm_num

/-- The g.f. of Mi * B. -/
def H (B : ℕ → ℕ → ℚ) : MvPowerSeries (Fin 2) ℚ := fun e => mul B (e 0) (e 1)

theorem H_rec (B : ℕ → ℕ → ℚ) (h : B 0 = Mi 0) :
    (1 + X 0 ^ 2) * H B = 1 - X 0 + X 0 * H (fun j => B (j + 1)) := by
  ext e
  rw [add_mul, one_mul, map_add, map_add, map_sub, X_pow_eq, X_def, coeff_monomial_mul,
    coeff_monomial_mul, coeff_one, coeff_monomial]
  simp only [coeff_apply, H, Finsupp.single_le_iff, Finsupp.ext_iff, Fin.forall_fin_two]
  rcases h' : e 0 with _ | _ | n
  · simp [mul, Mi, h]
  · simp [h', mul, Finset.sum_range_succ, Mi, h, neg_ite]
  · simp [h', ← mul_two]

theorem H_shift : H (fun j => Mi (j + 1)) = X 1 * H Mi - H (fun j => Mi (j - 1)) := by
  ext e
  rw [map_sub, X_def, coeff_monomial_mul]
  simp only [coeff_apply, H, mul, Mi.eq_2, mul_sub, Finset.sum_sub_distrib, Finsupp.single_le_iff]
  rcases h : e 1 with _ | k <;> simp [h]

end A126127Aux

open OMA.S_oeis_a126127 A126127Aux MvPowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a126127.main := by
  intro N n k hn hk
  have hQ : (Matrix.of fun i j : Fin N => Mi i j) * block N = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, block, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun l => Mi i l * M l j), mul_ext M i j N i.2, MiM]
    simp [Fin.ext_iff]
  have h := H_rec (fun j => Mi (j - 1)) rfl
  simp only [Nat.add_sub_cancel] at h
  have hG : H Mi = G := (MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2 (by
    linear_combination (1 + X 0 ^ 2) * H_rec Mi rfl + X 0 * (1 + X 0 ^ 2) * H_shift - X 0 * h)
  rw [← hG, ← Matrix.inv_pow', Matrix.inv_eq_left_inv hQ, sq, Matrix.mul_apply]
  simp only [coeff_apply, H, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun l => Mi n l * Mi l k), mul_ext Mi n k N hn]
  simp
