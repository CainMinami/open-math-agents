import OMAStatements.S_oeis_a227081_c2

namespace OMA.P_oeis_a227081_c2

open OMA.S_oeis_a227081_c2 PowerSeries

/-! ### Step 1: Auxiliary Motzkin triangle `M` and convolution identities -/

def M : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => 4 * M n 0 + M n 1
  | n + 1, k + 1 => M n k + 4 * M n (k + 1) + M n (k + 2)

lemma T_eq_zero_of_lt (n k : ℕ) (h : n < k) : T n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [T]
      rw [ih k' (by omega), ih (k' + 1) (by omega), ih (k' + 2) (by omega)]

lemma a_succ (n : ℕ) : (a (n + 1) : ℤ) = 6 * (a n : ℤ) - 4 * (T n 0 : ℤ) := by
  unfold a
  push_cast
  rw [Finset.sum_range_succ' (fun k => (T (n + 1) k : ℤ)) (n + 1)]
  have h0 : (T (n + 1) 0 : ℤ) = (T n 0 : ℤ) + (T n 1 : ℤ) := by exact_mod_cast (rfl : T (n + 1) 0 = T n 0 + T n 1)
  rw [h0]
  have hsum : ∑ k ∈ Finset.range (n + 1), (T (n + 1) (k + 1) : ℤ) =
      (∑ k ∈ Finset.range (n + 1), (T n k : ℤ)) +
      4 * (∑ k ∈ Finset.range (n + 1), (T n (k + 1) : ℤ)) +
      (∑ k ∈ Finset.range (n + 1), (T n (k + 2) : ℤ)) := by
    simp only [T, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum]
  have hs1 : ∑ k ∈ Finset.range (n + 1), (T n (k + 1) : ℤ) =
      (∑ k ∈ Finset.range (n + 1), (T n k : ℤ)) - (T n 0 : ℤ) := by
    have h1 := Finset.sum_range_succ (fun k => (T n k : ℤ)) (n + 1)
    have h2 := Finset.sum_range_succ' (fun k => (T n k : ℤ)) (n + 1)
    rw [T_eq_zero_of_lt n (n + 1) (by omega), Nat.cast_zero, add_zero] at h1
    linarith
  have hs2 : ∑ k ∈ Finset.range (n + 1), (T n (k + 2) : ℤ) =
      (∑ k ∈ Finset.range (n + 1), (T n (k + 1) : ℤ)) - (T n 1 : ℤ) := by
    have h1 := Finset.sum_range_succ (fun k => (T n (k + 1) : ℤ)) (n + 1)
    have h2 := Finset.sum_range_succ' (fun k => (T n (k + 1) : ℤ)) (n + 1)
    rw [T_eq_zero_of_lt n (n + 2) (by omega), Nat.cast_zero, add_zero] at h1
    have h2' : ∑ k ∈ Finset.range (n + 1), (T n (k + 1 + 1) : ℤ) =
        ∑ k ∈ Finset.range (n + 1), (T n (k + 2) : ℤ) := rfl
    rw [h2'] at h2
    linarith
  linarith

lemma M_conv (n : ℕ) : ∀ k : ℕ, M n (k + 1) = ∑ j ∈ Finset.range n, M j 0 * M (n - 1 - j) k := by
  induction n with
  | zero => intro k; simp [M]
  | succ n ih =>
    intro k
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, show n + 1 - 1 = n by omega]
    cases k with
    | zero =>
      simp only [M, mul_one]
      have h1 := ih 0
      have h2 := ih 1
      rw [h1, h2, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j < n := Finset.mem_range.mp hj
      rw [show n - j = (n - 1 - j) + 1 by omega, M]
      ring
    | succ k' =>
      simp only [M, mul_zero, add_zero]
      have h0 := ih k'
      have h1 := ih (k' + 1)
      have h2 := ih (k' + 2)
      rw [h0, h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j < n := Finset.mem_range.mp hj
      rw [show n - j = (n - 1 - j) + 1 by omega, M]
      ring

lemma T_conv (n : ℕ) : ∀ k : ℕ, T n (k + 1) = ∑ j ∈ Finset.range n, T j 0 * M (n - 1 - j) k := by
  induction n with
  | zero => intro k; simp [T]
  | succ n ih =>
    intro k
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, show n + 1 - 1 = n by omega]
    cases k with
    | zero =>
      simp only [T, M, mul_one]
      have h1 := ih 0
      have h2 := ih 1
      rw [h1, h2, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j < n := Finset.mem_range.mp hj
      rw [show n - j = (n - 1 - j) + 1 by omega, M]
      ring
    | succ k' =>
      simp only [T, M, mul_zero, add_zero]
      have h0 := ih k'
      have h1 := ih (k' + 1)
      have h2 := ih (k' + 2)
      rw [h0, h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j < n := Finset.mem_range.mp hj
      rw [show n - j = (n - 1 - j) + 1 by omega, M]
      ring

/-! ### Step 2: Generating functions and Mathar's 3rd-order recurrence -/

noncomputable def M0 : PowerSeries ℚ := PowerSeries.mk (fun n => (M n 0 : ℚ))
noncomputable def T0 : PowerSeries ℚ := PowerSeries.mk (fun n => (T n 0 : ℚ))
noncomputable def A : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))

lemma M0_eq : M0 = 1 + 4 * X * M0 + X ^ 2 * M0 ^ 2 := by
  ext n
  cases n with
  | zero => simp [M0, M]
  | succ n =>
    cases n with
    | zero =>
      rw [← map_ofNat C 4, mul_assoc, pow_two, mul_assoc]
      simp [M0, M, coeff_C_mul, coeff_succ_X_mul]
    | succ n =>
      have hrec : M (n + 2) 0 = 4 * M (n + 1) 0 + ∑ j ∈ Finset.range (n + 1), M j 0 * M (n - j) 0 := by
        change 4 * M (n + 1) 0 + M (n + 1) 1 = _
        rw [M_conv (n + 1) 0]; simp
      have hcast : (M (n + 2) 0 : ℚ) = 4 * (M (n + 1) 0 : ℚ) +
          ∑ j ∈ Finset.range (n + 1), (M j 0 : ℚ) * (M (n - j) 0 : ℚ) := by
        exact_mod_cast hrec
      simp only [map_add, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        zero_add]
      rw [mul_assoc, ← map_ofNat C 4, coeff_C_mul, coeff_succ_X_mul,
        pow_two, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, pow_two, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [M0, coeff_mk]
      exact hcast

lemma T0_eq : T0 = 1 + X * T0 + X ^ 2 * T0 * M0 := by
  ext n
  cases n with
  | zero => simp [T0, T]
  | succ n =>
    cases n with
    | zero => simp [T0, M0, T, M, coeff_succ_X_mul, pow_two, mul_assoc]
    | succ n =>
      have hrec : T (n + 2) 0 = T (n + 1) 0 + ∑ j ∈ Finset.range (n + 1), T j 0 * M (n - j) 0 := by
        change T (n + 1) 0 + T (n + 1) 1 = _
        rw [T_conv (n + 1) 0]; simp
      have hcast : (T (n + 2) 0 : ℚ) = (T (n + 1) 0 : ℚ) +
          ∑ j ∈ Finset.range (n + 1), (T j 0 : ℚ) * (M (n - j) 0 : ℚ) := by
        exact_mod_cast hrec
      simp only [map_add, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        zero_add, coeff_succ_X_mul]
      rw [mul_assoc, pow_two, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [T0, M0, coeff_mk]
      exact hcast

lemma A_eq : A = 1 + 6 * X * A - 4 * X * T0 := by
  ext n
  cases n with
  | zero => simp [A, a, T]
  | succ n =>
    have hrec : (a (n + 1) : ℚ) = 6 * (a n : ℚ) - 4 * (T n 0 : ℚ) := by
      exact_mod_cast a_succ n
    simp only [map_sub, map_add, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      zero_add]
    rw [mul_assoc, ← map_ofNat C 6, coeff_C_mul, coeff_succ_X_mul,
      mul_assoc, ← map_ofNat C 4, coeff_C_mul, coeff_succ_X_mul]
    simp only [A, T0, coeff_mk]
    exact hrec

end OMA.P_oeis_a227081_c2

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a227081_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let M0 := OMA.P_oeis_a227081_c2.M0
  let T0 := OMA.P_oeis_a227081_c2.T0
  let A := OMA.P_oeis_a227081_c2.A
  have hM : M0 = 1 + 4 * X * M0 + X ^ 2 * M0 ^ 2 := OMA.P_oeis_a227081_c2.M0_eq
  have hT : T0 = 1 + X * T0 + X ^ 2 * T0 * M0 := OMA.P_oeis_a227081_c2.T0_eq
  have hA : A = 1 + 6 * X * A - 4 * X * T0 := OMA.P_oeis_a227081_c2.A_eq
  have hS_ex : ∃ S : PowerSeries ℚ, S ^ 2 = 1 - 8 * X + 12 * X ^ 2 ∧
      constantCoeff S = 1 ∧ (1 + 2 * X + S) * T0 = 2 := by
    refine ⟨1 - 4 * X - 2 * X ^ 2 * M0, ?_, by simp, ?_⟩
    · linear_combination -4 * X ^ 2 * hM
    · linear_combination 2 * hT
  obtain ⟨S, hS, hS0, hT_S⟩ := hS_ex
  have hAS : (6 * X - 1 + 2 * S) * A = 1 := by
    have h2 : (1 + 2 * X + S) * (1 - 6 * X) * A = 1 - 6 * X + S := by
      linear_combination (1 + 2 * X + S) * hA - 4 * X * hT_S
    have h3 : (1 - 6 * X) * ((6 * X - 1 + 2 * S) * A - 1) = 0 := by
      have hunit : IsUnit (1 + 2 * X + S) :=
        isUnit_iff_constantCoeff.mpr (by simp [hS0])
      exact hunit.mul_right_eq_zero.mp (by linear_combination (6 * X - 1 + 2 * S) * h2 + 2 * hS)
    have hunit2 : IsUnit (1 - 6 * X : PowerSeries ℚ) :=
      isUnit_iff_constantCoeff.mpr (by simp)
    exact sub_eq_zero.mp (hunit2.mul_right_eq_zero.mp h3)
  have hD : (3 - 20 * X + 12 * X ^ 2) * A = 1 - 6 * X + 2 * S := by
    linear_combination (1 - 6 * X + 2 * S) * hAS - 4 * A * hS
  have e1 := congr(d⁄dX ℚ $hS)
  have e2 := congr(d⁄dX ℚ $hD)
  simp [← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have hODE :
      d⁄dX ℚ A * (3 * X - 26 * X ^ 2 + 52 * X ^ 3 - 24 * X ^ 4) +
      A * (-8 * X + 20 * X ^ 2 - 24 * X ^ 3) = -2 * X := by
    have h0 :
        d⁄dX ℚ A * (3 - 26 * X + 52 * X ^ 2 - 24 * X ^ 3) +
        A * (-8 + 20 * X - 24 * X ^ 2) = -2 := by
      have hmul : (1 - 8 * X + 12 * X ^ 2) * ((3 - 20 * X + 12 * X ^ 2) * d⁄dX ℚ A + (-20 + 24 * X) * A + 6) =
          2 * (-4 + 12 * X) * S := by
        linear_combination (1 - 8 * X + 12 * X ^ 2) * e2 + S * e1 - 2 * d⁄dX ℚ S * hS
      have hpoly : (1 - 6 * X) * (d⁄dX ℚ A * (3 - 26 * X + 52 * X ^ 2 - 24 * X ^ 3) +
          A * (-8 + 20 * X - 24 * X ^ 2) + 2) = 0 := by
        linear_combination hmul - (-4 + 12 * X) * hD
      have hunit : IsUnit (1 - 6 * X : PowerSeries ℚ) :=
        isUnit_iff_constantCoeff.mpr (by simp)
      have := hunit.mul_right_eq_zero.mp hpoly
      linear_combination this
    linear_combination X * h0
  have hcoeff := congrArg (coeff (m + 3)) hODE
  have hrat :
      3 * ((m + 3 : ℕ) : ℚ) * (OMA.S_oeis_a227081_c2.a (m + 3) : ℚ) +
        2 * (-13 * ((m + 3 : ℕ) : ℚ) + 9) * (OMA.S_oeis_a227081_c2.a (m + 3 - 1) : ℚ) +
        4 * (13 * ((m + 3 : ℕ) : ℚ) - 21) * (OMA.S_oeis_a227081_c2.a (m + 3 - 2) : ℚ) +
        24 * (-((m + 3 : ℕ) : ℚ) + 2) * (OMA.S_oeis_a227081_c2.a (m + 3 - 3) : ℚ) = 0 := by
    rcases m with _ | m <;>
    simp [A, OMA.P_oeis_a227081_c2.A, pow_succ, mul_sub, mul_add, ← mul_assoc,
      coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat C] at hcoeff ⊢ <;>
    linarith
  exact_mod_cast hrat
