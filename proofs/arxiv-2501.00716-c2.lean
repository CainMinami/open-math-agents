import OMAStatements.S_arxiv_2501_00716_c2

namespace OMA.P_2501

open Polynomial BigOperators
open scoped PowerSeries
open OMA.S_arxiv_2501_00716_c2

/-! ### Part 1: Simple Hurwitz polynomials `hxi` -/

lemma hxi_coeff_recurrence (n k : ℕ) :
    (hxi (n + 1)).coeff (k + 2) =
      (k : ℤ) * (hxi n).coeff k - ((k : ℤ) + 1) * (hxi n).coeff (k + 1) := by
  have hrew : hxi (n + 1) = X ^ 3 * derivative (hxi n) - X ^ 2 * derivative (hxi n) := by
    simp only [hxi]; ring
  rw [hrew, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']
  cases k with
  | zero =>
    simp [coeff_derivative]
  | succ k =>
    have h1 : 3 ≤ k + 1 + 2 := by omega
    have h2 : 2 ≤ k + 1 + 2 := by omega
    rw [if_pos h1, if_pos h2]
    have hs1 : k + 1 + 2 - 3 = k := by omega
    have hs2 : k + 1 + 2 - 2 = k + 1 := by omega
    rw [hs1, hs2, coeff_derivative, coeff_derivative]
    push_cast; ring

lemma hxi_coeff_low_zero (n : ℕ) (hn : 1 ≤ n) : ∀ k ≤ n, (hxi n).coeff k = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro k hk
    cases n with
    | zero =>
      have h1 : hxi 1 = X ^ 3 - X ^ 2 := by simp [hxi]; ring
      rw [h1, coeff_sub, coeff_X_pow, coeff_X_pow]
      interval_cases k <;> norm_num
    | succ m =>
      have hrew : hxi (m + 2) = X ^ 3 * derivative (hxi (m + 1)) - X ^ 2 * derivative (hxi (m + 1)) := by
        simp only [hxi]; ring
      rw [hrew, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']
      have hIH := ih (by omega)
      by_cases h3 : 3 ≤ k
      · have h2 : 2 ≤ k := by omega
        rw [if_pos h3, if_pos h2, coeff_derivative, coeff_derivative]
        rw [hIH (k - 3 + 1) (by omega), hIH (k - 2 + 1) (by omega)]
        ring
      · by_cases h2 : 2 ≤ k
        · rw [if_neg h3, if_pos h2, coeff_derivative, hIH (k - 2 + 1) (by omega)]
          ring
        · rw [if_neg h3, if_neg h2]; ring

lemma hxi_coeff_gt (n : ℕ) : ∀ k, 2 * n + 1 < k → (hxi n).coeff k = 0 := by
  induction n with
  | zero =>
    intro k hk
    have h2 : (X - 1 : ℤ[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      simp
    exact coeff_eq_zero_of_natDegree_lt (by dsimp [hxi]; omega)
  | succ n ih =>
    intro k hk
    have hrew : hxi (n + 1) = X ^ 3 * derivative (hxi n) - X ^ 2 * derivative (hxi n) := by
      simp only [hxi]; ring
    rw [hrew, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']
    have h3 : 3 ≤ k := by omega
    have h2 : 2 ≤ k := by omega
    rw [if_pos h3, if_pos h2, coeff_derivative, coeff_derivative]
    rw [ih (k - 3 + 1) (by omega), ih (k - 2 + 1) (by omega)]
    ring

lemma hxi_coeff_lead (n : ℕ) :
    1 ≤ n → (hxi n).coeff (2 * n + 1) = ((2 * n - 1).doubleFactorial : ℤ) := by
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    have hr := hxi_coeff_recurrence n (2 * n + 1)
    have hidx : 2 * (n + 1) + 1 = 2 * n + 1 + 2 := by omega
    rw [hidx, hr, hxi_coeff_gt n (2 * n + 1 + 1) (by omega)]
    cases n with
    | zero =>
      have h1 : hxi 0 = X - 1 := rfl
      simp [h1, coeff_one]
    | succ m =>
      have hIH := ih (by omega)
      have hdf : (2 * (m + 1 + 1) - 1).doubleFactorial =
          (2 * (m + 1) + 1) * (2 * (m + 1) - 1).doubleFactorial := by
        have heq1 : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
        rw [heq1, Nat.doubleFactorial_add_two]
        congr 1
      rw [hIH, hdf]
      push_cast; ring

lemma hxi_natDegree (n : ℕ) (hn : 1 ≤ n) : (hxi n).natDegree = 2 * n + 1 := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    exact hxi_coeff_gt n
  · apply le_natDegree_of_ne_zero
    rw [hxi_coeff_lead n hn]
    exact_mod_cast (Nat.doubleFactorial_pos (2 * n - 1)).ne'

lemma hxi_coeff_sublead (n : ℕ) (hn : 1 ≤ n) :
    3 * (hxi n).coeff (2 * n) = -((2 * n + 1).doubleFactorial : ℤ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hr := hxi_coeff_recurrence n (2 * n)
    have hidx : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [hidx, hr]
    cases n with
    | zero =>
      have h1 : hxi 0 = X - 1 := rfl
      simp [h1, coeff_one]
    | succ m =>
      have hIH := ih (by omega)
      have hlead := hxi_coeff_lead (m + 1) (by omega)
      have hdf1 : (2 * (m + 1 + 1) + 1).doubleFactorial =
          (2 * m + 5) * (2 * (m + 1) + 1).doubleFactorial := by
        have h1 : 2 * (m + 1 + 1) + 1 = (2 * (m + 1) + 1) + 2 := by omega
        rw [h1, Nat.doubleFactorial_add_two, show 2 * (m + 1) + 1 + 2 = 2 * m + 5 by omega]
      have hdf2 : (2 * (m + 1) + 1).doubleFactorial =
          (2 * m + 3) * (2 * (m + 1) - 1).doubleFactorial := by
        have h1 : 2 * (m + 1) + 1 = (2 * (m + 1) - 1) + 2 := by omega
        rw [h1, Nat.doubleFactorial_add_two, show 2 * (m + 1) - 1 + 2 = 2 * m + 3 by omega]
      rw [hdf2] at hIH
      rw [show 2 * (m + 1) + 2 + 1 = 2 * (m + 1 + 1) + 1 by omega, hdf1, hdf2, hlead]
      push_cast at hIH ⊢
      linear_combination (2 * (m : ℤ) + 2) * hIH

lemma hxi_coeff_min (n : ℕ) (hn : 1 ≤ n) :
    (hxi n).coeff (n + 1) = (-1) ^ n * (n.factorial : ℤ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have h1 : hxi 1 = X ^ 3 - X ^ 2 := by simp [hxi]; ring
      rw [h1, coeff_sub, coeff_X_pow, coeff_X_pow]
      norm_num
    | succ m =>
      have hr := hxi_coeff_recurrence (m + 1) (m + 1)
      have hidx : m + 1 + 1 + 1 = m + 1 + 2 := by omega
      rw [hidx, hr, hxi_coeff_low_zero (m + 1) (by omega) (m + 1) le_rfl]
      rw [ih (by omega), Nat.factorial_succ (m + 1)]
      push_cast; ring

lemma hxi_coeff_an_rec (n : ℕ) (hn : 2 ≤ n) :
    (hxi n).coeff (n + 2) =
      -((n + 1) * (hxi (n - 1)).coeff (n + 1) + (-1) ^ n * (n.factorial : ℤ)) := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    have hr := hxi_coeff_recurrence m (m + 1)
    rw [show m + 1 - 1 = m by omega, show (m + 1) + 2 = (m + 1) + 2 by rfl]
    rw [hr, hxi_coeff_min m hm, Nat.factorial_succ m]
    push_cast
    ring

lemma hxi_eval_zero_one (n : ℕ) (hn : 1 ≤ n) :
    (hxi n).eval 0 = 0 ∧ (hxi n).eval 1 = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    simp [hxi]

lemma hxi_an_closed (n : ℕ) (hn : 1 ≤ n) :
    ((hxi n).coeff (n + 2) : ℚ) =
      (-1 : ℚ) ^ (n - 1) * ((n + 1).factorial : ℚ) *
        (S_arxiv_2501_00716_c2.harmonic (n + 1) - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hc : (hxi 1).coeff 3 = 1 := by
        simpa using hxi_coeff_lead 1 le_rfl
      rw [show (1 : ℕ) + 2 = 3 by rfl, hc]
      norm_num [S_arxiv_2501_00716_c2.harmonic, Finset.Icc_eq_cons_Ioc]
    | succ k =>
      have hrec := hxi_coeff_an_rec (k + 2) (by omega)
      have hrecQ : ((hxi (k + 2)).coeff (k + 4) : ℚ) =
          -((k + 3 : ℚ) * ((hxi (k + 1)).coeff (k + 3) : ℚ) +
            (-1 : ℚ) ^ (k + 2) * ((k + 2).factorial : ℚ)) := by
        exact_mod_cast hrec
      have hH : S_arxiv_2501_00716_c2.harmonic (k + 3) =
          S_arxiv_2501_00716_c2.harmonic (k + 2) + (1 : ℚ) / (k + 3 : ℚ) := by
        unfold S_arxiv_2501_00716_c2.harmonic
        rw [show Finset.Icc 1 (k + 3) = insert (k + 3) (Finset.Icc 1 (k + 2)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        push_cast; ring
      have hIH := ih (by omega)
      rw [show k + 1 + 1 = k + 2 by omega, show k + 1 - 1 = k by omega] at hIH
      rw [show k + 2 - 1 = k + 1 by omega, show k + 2 + 1 = k + 3 by omega]
      rw [hrecQ, hIH, hH, Nat.factorial_succ (k + 2)]
      push_cast
      have hne : (k + 3 : ℚ) ≠ 0 := by positivity
      field_simp [hne]
      ring

/-! ### Part 2: Apery `A_n` and `B_n` recurrences via exact telescoping -/

private def uNK (n k : ℕ) : ℚ :=
  (n.choose k : ℚ) * ((n + k).choose k : ℚ)

private lemma aperyCoeff_eq_uNK_sq (n k : ℕ) :
    (aperyCoeff n k : ℚ) = (uNK n k) ^ 2 := by
  simp only [aperyCoeff, uNK]; push_cast; ring

private lemma uNK_pos {n k : ℕ} (hk : k ≤ n) : 0 < uNK n k := by
  unfold uNK
  have h1 : 0 < n.choose k := Nat.choose_pos hk
  have h2 : 0 < (n + k).choose k := Nat.choose_pos (by omega)
  positivity

private lemma uNK_eq_zero_of_lt {n k : ℕ} (hk : n < k) : uNK n k = 0 := by
  simp [uNK, Nat.choose_eq_zero_of_lt hk]

private lemma aperyCoeff_eq_zero_of_lt {n k : ℕ} (hk : n < k) :
    (aperyCoeff n k : ℚ) = 0 := by
  rw [aperyCoeff_eq_uNK_sq, uNK_eq_zero_of_lt hk]; ring

private lemma succ_mul_choose_eq' (a b : ℕ) :
    (a + 1).choose (b + 1) * (b + 1) = a.choose b * (a + 1) := by
  by_cases h : b ≤ a
  · have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : b + 1 ≤ a + 1)
    have h2 := Nat.choose_mul_factorial_mul_factorial h
    have hsub : a + 1 - (b + 1) = a - b := by omega
    rw [hsub, Nat.factorial_succ b, Nat.factorial_succ a] at h1
    have hmul :
        ((a + 1).choose (b + 1) * (b + 1)) * (b.factorial * (a - b).factorial) =
        (a.choose b * (a + 1)) * (b.factorial * (a - b).factorial) := by
      calc ((a + 1).choose (b + 1) * (b + 1)) * (b.factorial * (a - b).factorial)
          = (a + 1).choose (b + 1) * ((b + 1) * b.factorial) * (a - b).factorial := by ring
        _ = (a + 1) * a.factorial := h1
        _ = (a + 1) * (a.choose b * b.factorial * (a - b).factorial) := by rw [h2]
        _ = (a.choose b * (a + 1)) * (b.factorial * (a - b).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
  · rw [Nat.choose_eq_zero_of_lt (by omega : a + 1 < b + 1),
        Nat.choose_eq_zero_of_lt (by omega : a < b)]
    simp

private lemma choose_mul_sub_eq (a b : ℕ) (h : b ≤ a) :
    (a + 1).choose b * (a + 1 - b) = a.choose b * (a + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : b ≤ a + 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial h
  have hsub : a + 1 - b = (a - b) + 1 := by omega
  rw [hsub, Nat.factorial_succ (a - b), Nat.factorial_succ a] at h1
  have hmul :
      ((a + 1).choose b * (a + 1 - b)) * (b.factorial * (a - b).factorial) =
      (a.choose b * (a + 1)) * (b.factorial * (a - b).factorial) := by
    rw [hsub]
    calc ((a + 1).choose b * ((a - b) + 1)) * (b.factorial * (a - b).factorial)
        = (a + 1).choose b * b.factorial * (((a - b) + 1) * (a - b).factorial) := by ring
      _ = (a + 1) * a.factorial := h1
      _ = (a + 1) * (a.choose b * b.factorial * (a - b).factorial) := by rw [h2]
      _ = (a.choose b * (a + 1)) * (b.factorial * (a - b).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul

private lemma uNK_succ_n (n k : ℕ) (hk : k ≤ n) :
    ((n : ℚ) + 1 - (k : ℚ)) * uNK (n + 1) k = ((n : ℚ) + 1 + (k : ℚ)) * uNK n k := by
  have h1 : ((n + 1).choose k : ℚ) * ((n + 1 - k : ℕ) : ℚ) = (n.choose k : ℚ) * (n + 1 : ℚ) := by
    exact_mod_cast choose_mul_sub_eq n k hk
  have h2 : ((n + 1 + k).choose k : ℚ) * ((n + 1 : ℕ) : ℚ) =
      ((n + k).choose k : ℚ) * ((n + 1 + k : ℕ) : ℚ) := by
    have hnat := choose_mul_sub_eq (n + k) k (by omega)
    have hsub : n + k + 1 - k = n + 1 := by omega
    rw [hsub] at hnat
    have heq : n + 1 + k = n + k + 1 := by omega
    rw [heq]; exact_mod_cast hnat
  have hcast : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - (k : ℚ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at h1
  push_cast at h2
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  unfold uNK
  have : ((n : ℚ) + 1) * (((n : ℚ) + 1 - (k : ℚ)) * (((n + 1).choose k : ℚ) *
      ((n + 1 + k).choose k : ℚ))) =
      ((n : ℚ) + 1) * (((n : ℚ) + 1 + (k : ℚ)) * ((n.choose k : ℚ) * ((n + k).choose k : ℚ))) := by
    calc ((n : ℚ) + 1) * (((n : ℚ) + 1 - (k : ℚ)) * (((n + 1).choose k : ℚ) *
            ((n + 1 + k).choose k : ℚ)))
        = (((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - (k : ℚ))) *
            (((n + 1 + k).choose k : ℚ) * ((n : ℚ) + 1)) := by ring
      _ = ((n.choose k : ℚ) * ((n : ℚ) + 1)) *
            (((n + k).choose k : ℚ) * ((n : ℚ) + 1 + (k : ℚ))) := by rw [h1, h2]
      _ = ((n : ℚ) + 1) * (((n : ℚ) + 1 + (k : ℚ)) *
            ((n.choose k : ℚ) * ((n + k).choose k : ℚ))) := by ring
  exact mul_left_cancel₀ hn1 this

private lemma uNK_succ_k (n k : ℕ) :
    ((k : ℚ) + 1) ^ 2 * uNK n (k + 1) =
      ((n : ℚ) - (k : ℚ)) * ((n : ℚ) + (k : ℚ) + 1) * uNK n k := by
  by_cases hk : k ≤ n
  · have h1 : (n.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
        (n.choose k : ℚ) * ((n - k : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_succ_right_eq n k
    have h2 : ((n + k + 1).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
        ((n + k).choose k : ℚ) * ((n + k + 1 : ℕ) : ℚ) := by
      exact_mod_cast succ_mul_choose_eq' (n + k) k
    rw [Nat.cast_sub hk] at h1
    push_cast at h1 h2
    unfold uNK
    have heq : n + (k + 1) = n + k + 1 := by omega
    rw [heq]
    calc ((k : ℚ) + 1) ^ 2 * ((n.choose (k + 1) : ℚ) * ((n + k + 1).choose (k + 1) : ℚ))
        = ((n.choose (k + 1) : ℚ) * ((k : ℚ) + 1)) *
            (((n + k + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1)) := by ring
      _ = ((n.choose k : ℚ) * ((n : ℚ) - (k : ℚ))) *
            (((n + k).choose k : ℚ) * ((n : ℚ) + (k : ℚ) + 1)) := by rw [h1, h2]
      _ = ((n : ℚ) - (k : ℚ)) * ((n : ℚ) + (k : ℚ) + 1) *
            ((n.choose k : ℚ) * ((n + k).choose k : ℚ)) := by ring
  · have hlt1 : n < k := by omega
    have hlt2 : n < k + 1 := by omega
    rw [uNK_eq_zero_of_lt hlt1, uNK_eq_zero_of_lt hlt2]; ring

private lemma uNK_diag_succ (n : ℕ) :
    ((n : ℚ) + 1) * uNK (n + 1) (n + 1) = 2 * (2 * (n : ℚ) + 1) * uNK n n := by
  have h : (n + 1) * (2 * n + 2).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
    have h1 := succ_mul_choose_eq' (2 * n) n
    have h2 : (2 * n + 1).choose n * 2 = (2 * n + 2).choose (n + 1) := by
      have hs := Nat.choose_succ_succ (2 * n + 1) n
      have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
        rw [Nat.choose_symm_of_eq_add (by omega : 2 * n + 1 = n + (n + 1))]
      change (2 * n + 2).choose (n + 1) = (2 * n + 1).choose n + (2 * n + 1).choose (n + 1) at hs
      rw [hsym] at hs
      linarith
    have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
      rw [Nat.choose_symm_of_eq_add (by omega : 2 * n + 1 = n + (n + 1))]
    rw [hsym] at h1
    nlinarith
  have hq : ((n : ℚ) + 1) * ((2 * n + 2).choose (n + 1) : ℚ) =
      2 * (2 * (n : ℚ) + 1) * ((2 * n).choose n : ℚ) := by
    exact_mod_cast h
  unfold uNK
  rw [Nat.choose_self, Nat.choose_self]
  rw [show n + 1 + (n + 1) = 2 * n + 2 by omega, show n + n = 2 * n by omega]
  simpa using hq

private lemma uNK_diag_eq (n : ℕ) : uNK n n = ((2 * n).choose n : ℚ) := by
  unfold uNK; rw [Nat.choose_self, show n + n = 2 * n by omega]; simp

private lemma uNK_prev_succ (n k : ℕ) (hk : k ≤ n) :
    ((n : ℚ) + 1 + (k : ℚ)) * uNK n k =
      ((n : ℚ) + 1) * (n.choose k : ℚ) * ((n + 1 + k).choose k : ℚ) := by
  have h2 : ((n + 1 + k).choose k : ℚ) * ((n + 1 : ℕ) : ℚ) =
      ((n + k).choose k : ℚ) * ((n + 1 + k : ℕ) : ℚ) := by
    have hnat := choose_mul_sub_eq (n + k) k (by omega)
    have hsub : n + k + 1 - k = n + 1 := by omega
    rw [hsub] at hnat
    have heq : n + 1 + k = n + k + 1 := by omega
    rw [heq]; exact_mod_cast hnat
  push_cast at h2
  unfold uNK
  calc ((n : ℚ) + 1 + (k : ℚ)) * ((n.choose k : ℚ) * ((n + k).choose k : ℚ))
      = (n.choose k : ℚ) * (((n + k).choose k : ℚ) * ((n : ℚ) + 1 + (k : ℚ))) := by ring
    _ = (n.choose k : ℚ) * (((n + 1 + k).choose k : ℚ) * ((n : ℚ) + 1)) := by rw [← h2]
    _ = ((n : ℚ) + 1) * (n.choose k : ℚ) * ((n + 1 + k).choose k : ℚ) := by ring

private def gA (n k : ℕ) : ℚ :=
  4 * (2 * (n : ℚ) + 1) * (2 * (k : ℚ) ^ 2 + (k : ℚ) - (2 * (n : ℚ) + 1) ^ 2) * (uNK n k) ^ 2

private lemma gA_eq_zero_of_lt {n k : ℕ} (hk : n < k) : gA n k = 0 := by
  simp [gA, uNK_eq_zero_of_lt hk]

private def aperyL (n k : ℕ) : ℚ :=
  ((n : ℚ) + 2) ^ 3 * (uNK (n + 2) k) ^ 2 -
    (34 * ((n : ℚ) + 1) ^ 3 + 51 * ((n : ℚ) + 1) ^ 2 + 27 * ((n : ℚ) + 1) + 5) *
      (uNK (n + 1) k) ^ 2 +
    ((n : ℚ) + 1) ^ 3 * (uNK n k) ^ 2

private lemma aperyL_telescope (n k : ℕ) :
    aperyL n k = gA (n + 1) k - (if k = 0 then 0 else gA (n + 1) (k - 1)) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [aperyL, gA, uNK, Nat.choose_zero_right, Nat.cast_one, mul_one, one_pow,
      Nat.cast_zero, ↓reduceIte, sub_zero]
    push_cast; ring
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_eq_add_one]
    by_cases hle : j + 1 ≤ n + 1
    · have h1 := uNK_succ_n (n + 1) (j + 1) hle
      by_cases hjn : j + 1 = n + 1
      · -- k = n + 1
        have hj_eq : j = n := by omega
        subst j
        have hz : uNK n (n + 1) = 0 := uNK_eq_zero_of_lt (by omega)
        have hprev := uNK_succ_k (n + 1) n
        set U := uNK (n + 1) (n + 1)
        have hU2 : uNK (n + 2) (n + 1) = (2 * (n : ℚ) + 3) * U := by
          push_cast at h1; linarith
        have hUp : uNK (n + 1) n = ((n : ℚ) + 1) ^ 2 / (2 * (n : ℚ) + 2) * U := by
          have hd : 2 * (n : ℚ) + 2 ≠ 0 := by positivity
          have hprev' : ((n : ℚ) + 1) ^ 2 * U = (2 * (n : ℚ) + 2) * uNK (n + 1) n := by
            push_cast at hprev; linarith
          calc uNK (n + 1) n
              = (2 * (n : ℚ) + 2) * uNK (n + 1) n / (2 * (n : ℚ) + 2) := by field_simp [hd]
            _ = ((n : ℚ) + 1) ^ 2 * U / (2 * (n : ℚ) + 2) := by rw [← hprev']
            _ = ((n : ℚ) + 1) ^ 2 / (2 * (n : ℚ) + 2) * U := by ring
        simp only [aperyL, gA, hz, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
        rw [hU2, hUp]
        dsimp only [U]
        have hd : 2 * (n : ℚ) + 2 ≠ 0 := by positivity
        push_cast; field_simp [hd]; ring
      · -- 1 ≤ k ≤ n
        have hle_n : j + 1 ≤ n := by omega
        have h2 := uNK_succ_n n (j + 1) hle_n
        have hprev := uNK_succ_k (n + 1) j
        set U := uNK (n + 1) (j + 1)
        have hd1 : (n : ℚ) + 2 - ((j : ℚ) + 1) ≠ 0 := by
          have : (j : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hle_n
          linarith
        have hd2 : (n : ℚ) + 1 + ((j : ℚ) + 1) ≠ 0 := by positivity
        have hU2 : uNK (n + 2) (j + 1) =
            ((n : ℚ) + 2 + ((j : ℚ) + 1)) / ((n : ℚ) + 2 - ((j : ℚ) + 1)) * U := by
          push_cast at h1; field_simp [hd1]; linarith
        have hU0 : uNK n (j + 1) =
            ((n : ℚ) + 1 - ((j : ℚ) + 1)) / ((n : ℚ) + 1 + ((j : ℚ) + 1)) * U := by
          push_cast at h2; field_simp [hd2]; linarith
        have hUp : uNK (n + 1) j =
            ((j : ℚ) + 1) ^ 2 / (((n : ℚ) + 2 - ((j : ℚ) + 1)) * ((n : ℚ) + 1 + ((j : ℚ) + 1))) * U := by
          push_cast at hprev; field_simp [hd1, hd2]; linarith
        simp only [aperyL, gA]
        rw [hU2, hU0, hUp]
        push_cast; field_simp [hd1, hd2]; ring
    · by_cases heq : j + 1 = n + 2
      · -- k = n + 2
        have hj_eq : j = n + 1 := by omega
        subst hj_eq
        have hz1 : uNK (n + 1) (n + 2) = 0 := uNK_eq_zero_of_lt (by omega)
        have hz0 : uNK n (n + 2) = 0 := uNK_eq_zero_of_lt (by omega)
        have hdj := uNK_diag_succ (n + 1)
        set U := uNK (n + 1) (n + 1)
        have hd : (n : ℚ) + 2 ≠ 0 := by positivity
        have hU2 : uNK (n + 2) (n + 2) = 2 * (2 * (n : ℚ) + 3) / ((n : ℚ) + 2) * U := by
          push_cast at hdj; field_simp [hd]; linarith
        simp only [aperyL, gA, hz1, hz0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, add_zero]
        rw [hU2]
        push_cast; field_simp [hd]; ring
      · -- k > n + 2
        have hgt1 : n + 2 < j + 1 := by omega
        have hgt2 : n + 1 < j + 1 := by omega
        have hgt3 : n < j + 1 := by omega
        have hgt4 : n + 1 < j := by omega
        simp [aperyL, gA, uNK_eq_zero_of_lt hgt1, uNK_eq_zero_of_lt hgt2,
          uNK_eq_zero_of_lt hgt3, uNK_eq_zero_of_lt hgt4]

private lemma sum_telescope (f : ℕ → ℚ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (f k - if k = 0 then 0 else f (k - 1)) = f N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

lemma aperyA_rec (n : ℕ) (hn : 1 ≤ n) : aperyRecAt aperyA n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hrewA : ∀ r : ℕ, r ≤ m + 2 →
      aperyA r = ∑ k ∈ Finset.range (m + 3), (uNK r k) ^ 2 := by
    intro r hr
    unfold aperyA
    simp_rw [aperyCoeff_eq_uNK_sq]
    apply Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ m + 3))
    intro k _ hk
    have : r < k := by simp only [Finset.mem_range] at hk; omega
    simp [uNK_eq_zero_of_lt this]
  unfold aperyRecAt
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [show m + 1 + 1 = m + 2 by omega]
  rw [hrewA (m + 2) le_rfl, hrewA (m + 1) (by omega), hrewA m (by omega)]
  have hcomb :
      ((m + 1 : ℕ) + 1 : ℚ) ^ 3 * ∑ k ∈ Finset.range (m + 3), (uNK (m + 2) k) ^ 2 -
        (34 * ((m + 1 : ℕ) : ℚ) ^ 3 + 51 * ((m + 1 : ℕ) : ℚ) ^ 2 +
          27 * ((m + 1 : ℕ) : ℚ) + 5) * ∑ k ∈ Finset.range (m + 3), (uNK (m + 1) k) ^ 2 +
        ((m + 1 : ℕ) : ℚ) ^ 3 * ∑ k ∈ Finset.range (m + 3), (uNK m k) ^ 2 =
      ∑ k ∈ Finset.range (m + 3), aperyL m k := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    unfold aperyL; push_cast; ring
  rw [hcomb]
  simp_rw [aperyL_telescope m]
  rw [sum_telescope (gA (m + 1)) (m + 2)]
  exact gA_eq_zero_of_lt (by omega)

/-! ### Part 3: Closed form for `S(n+1, M) - S(n, M)` and Apery `B_n` recurrence -/

private def aperyT (n m : ℕ) : ℚ :=
  -((-1 : ℚ) ^ m / (2 * (m : ℚ) ^ 3 * (n.choose m : ℚ) * ((n + m).choose m : ℚ)))

private lemma aperyS_eq_sum_aperyT (n k : ℕ) :
    aperyS n k = ∑ m ∈ Finset.Icc 1 k, aperyT n m := by
  simp [aperyS, aperyT]

private lemma aperyS_succ (n k : ℕ) :
    aperyS n (k + 1) = aperyS n k + aperyT n (k + 1) := by
  rw [aperyS_eq_sum_aperyT, aperyS_eq_sum_aperyT]
  rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp)]
  ring

private lemma aperyS_zero (n : ℕ) : aperyS n 0 = 0 := by
  simp [aperyS]

private lemma aperyS_diff (n M : ℕ) (hM : M ≤ n) :
    1 / ((n : ℚ) + 1) ^ 3 + aperyS (n + 1) M - aperyS n M =
      (-1 : ℚ) ^ M / (((n : ℚ) + 1) ^ 3 * (n.choose M : ℚ) * ((n + M + 1).choose M : ℚ)) := by
  induction M with
  | zero => simp [aperyS_zero]
  | succ j ih =>
    have hj : j ≤ n := by omega
    rw [aperyS_succ (n + 1) j, aperyS_succ n j]
    have hIH := ih hj
    have hstep :
        (-1 : ℚ) ^ j / (((n : ℚ) + 1) ^ 3 * (n.choose j : ℚ) * ((n + j + 1).choose j : ℚ)) +
          aperyT (n + 1) (j + 1) - aperyT n (j + 1) =
        (-1 : ℚ) ^ (j + 1) /
          (((n : ℚ) + 1) ^ 3 * (n.choose (j + 1) : ℚ) * ((n + j + 2).choose (j + 1) : ℚ)) := by
      have c1 : (n.choose (j + 1) : ℚ) * ((j : ℚ) + 1) =
          (n.choose j : ℚ) * ((n : ℚ) - (j : ℚ)) := by
        have h := Nat.choose_succ_right_eq n j
        have hq : (n.choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
            (n.choose j : ℚ) * ((n - j : ℕ) : ℚ) := by exact_mod_cast h
        rw [Nat.cast_sub hj] at hq; push_cast at hq; exact hq
      have c2 : ((n + j + 2).choose (j + 1) : ℚ) * ((j : ℚ) + 1) =
          ((n + j + 1).choose j : ℚ) * ((n : ℚ) + (j : ℚ) + 2) := by
        have hq : ((n + j + 2).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
            ((n + j + 1).choose j : ℚ) * ((n + j + 2 : ℕ) : ℚ) := by
          exact_mod_cast succ_mul_choose_eq' (n + j + 1) j
        push_cast at hq; exact hq
      have c3 : ((n + 1).choose (j + 1) : ℚ) * ((n : ℚ) - (j : ℚ)) =
          (n.choose (j + 1) : ℚ) * ((n : ℚ) + 1) := by
        have hnat := choose_mul_sub_eq n (j + 1) hM
        have hsub : n + 1 - (j + 1) = n - j := by omega
        rw [hsub] at hnat
        have hqc : ((n + 1).choose (j + 1) : ℚ) * ((n - j : ℕ) : ℚ) =
            (n.choose (j + 1) : ℚ) * ((n + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
        rw [Nat.cast_sub hj] at hqc; push_cast at hqc; exact hqc
      have c4 : ((n + j + 2).choose (j + 1) : ℚ) * ((n : ℚ) + 1) =
          ((n + j + 1).choose (j + 1) : ℚ) * ((n : ℚ) + (j : ℚ) + 2) := by
        have hnat := choose_mul_sub_eq (n + j + 1) (j + 1) (by omega)
        have hsub : n + j + 1 + 1 - (j + 1) = n + 1 := by omega
        rw [hsub] at hnat
        have hqc : ((n + j + 2).choose (j + 1) : ℚ) * ((n + 1 : ℕ) : ℚ) =
            ((n + j + 1).choose (j + 1) : ℚ) * ((n + j + 2 : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at hqc; exact hqc
      set A := (n.choose j : ℚ)
      set B := ((n + j + 1).choose j : ℚ)
      have hA : 0 < A := by dsimp only [A]; exact_mod_cast Nat.choose_pos hj
      have hB : 0 < B := by dsimp only [B]; exact_mod_cast Nat.choose_pos (by omega : j ≤ n + j + 1)
      have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      have hnj : (n : ℚ) - (j : ℚ) ≠ 0 := by
        have : (j : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hM
        linarith
      have hnj2 : (n : ℚ) + (j : ℚ) + 2 ≠ 0 := by positivity
      have e1 : (n.choose (j + 1) : ℚ) = A * ((n : ℚ) - (j : ℚ)) / ((j : ℚ) + 1) := by
        field_simp [hj1]; linarith
      have e2 : ((n + j + 2).choose (j + 1) : ℚ) = B * ((n : ℚ) + (j : ℚ) + 2) / ((j : ℚ) + 1) := by
        field_simp [hj1]; linarith
      have e3 : ((n + 1).choose (j + 1) : ℚ) = A * ((n : ℚ) + 1) / ((j : ℚ) + 1) := by
        have h : ((n + 1).choose (j + 1) : ℚ) * ((n : ℚ) - (j : ℚ)) * ((j : ℚ) + 1) =
            A * ((n : ℚ) + 1) * ((n : ℚ) - (j : ℚ)) := by
          calc ((n + 1).choose (j + 1) : ℚ) * ((n : ℚ) - (j : ℚ)) * ((j : ℚ) + 1)
              = (n.choose (j + 1) : ℚ) * ((n : ℚ) + 1) * ((j : ℚ) + 1) := by rw [c3]
            _ = ((n.choose (j + 1) : ℚ) * ((j : ℚ) + 1)) * ((n : ℚ) + 1) := by ring
            _ = (A * ((n : ℚ) - (j : ℚ))) * ((n : ℚ) + 1) := by rw [c1]
            _ = A * ((n : ℚ) + 1) * ((n : ℚ) - (j : ℚ)) := by ring
        field_simp [hj1]
        exact mul_right_cancel₀ hnj (by linarith)
      have e4 : ((n + j + 1).choose (j + 1) : ℚ) = B * ((n : ℚ) + 1) / ((j : ℚ) + 1) := by
        have h : ((n + j + 1).choose (j + 1) : ℚ) * ((n : ℚ) + (j : ℚ) + 2) * ((j : ℚ) + 1) =
            B * ((n : ℚ) + 1) * ((n : ℚ) + (j : ℚ) + 2) := by
          calc ((n + j + 1).choose (j + 1) : ℚ) * ((n : ℚ) + (j : ℚ) + 2) * ((j : ℚ) + 1)
              = ((n + j + 2).choose (j + 1) : ℚ) * ((n : ℚ) + 1) * ((j : ℚ) + 1) := by rw [c4]
            _ = (((n + j + 2).choose (j + 1) : ℚ) * ((j : ℚ) + 1)) * ((n : ℚ) + 1) := by ring
            _ = (B * ((n : ℚ) + (j : ℚ) + 2)) * ((n : ℚ) + 1) := by rw [c2]
            _ = B * ((n : ℚ) + 1) * ((n : ℚ) + (j : ℚ) + 2) := by ring
        field_simp [hj1]
        exact mul_right_cancel₀ hnj2 (by linarith)
      unfold aperyT
      rw [show n + 1 + (j + 1) = n + j + 2 by omega, show n + (j + 1) = n + j + 1 by omega]
      rw [e1, e2, e3, e4]
      push_cast
      field_simp [hA.ne', hB.ne', hj1, hn1, hnj, hnj2]
      ring
    rw [show n + (j + 1) + 1 = n + j + 2 by omega]
    linarith

private lemma aperyS_diff_diag (n : ℕ) :
    1 / ((n : ℚ) + 1) ^ 3 + aperyS (n + 1) (n + 1) - aperyS n (n + 1) =
      5 * (-1 : ℚ) ^ n / (2 * ((n : ℚ) + 1) ^ 3 * ((2 * n + 2).choose (n + 1) : ℚ)) := by
  rw [aperyS_succ (n + 1) n, aperyS_succ n n]
  have hz : aperyT n (n + 1) = 0 := by simp [aperyT]
  rw [hz, add_zero]
  have hIH := aperyS_diff n n le_rfl
  rw [Nat.choose_self] at hIH
  have hsym : (2 * n + 2).choose (n + 1) = 2 * (2 * n + 1).choose n := by
    have h1 := Nat.choose_succ_succ (2 * n + 1) n
    have h2 : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
      rw [Nat.choose_symm_of_eq_add (by omega : 2 * n + 1 = n + (n + 1))]
    change (2 * n + 2).choose (n + 1) = (2 * n + 1).choose n + (2 * n + 1).choose (n + 1) at h1
    rw [h1, h2]; ring
  have hpos : (0 : ℚ) < ((2 * n + 1).choose n : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n + 1)
  have hrel : ((2 * n + 2).choose (n + 1) : ℚ) = 2 * ((2 * n + 1).choose n : ℚ) := by
    exact_mod_cast hsym
  have ht : aperyT (n + 1) (n + 1) =
      (-1 : ℚ) ^ n / (2 * ((n : ℚ) + 1) ^ 3 * ((2 * n + 2).choose (n + 1) : ℚ)) := by
    unfold aperyT
    rw [Nat.choose_self, show n + 1 + (n + 1) = 2 * n + 2 by omega]
    push_cast; ring
  have hIH' : 1 / ((n : ℚ) + 1) ^ 3 + aperyS (n + 1) n - aperyS n n =
      (-1 : ℚ) ^ n / (((n : ℚ) + 1) ^ 3 * ((2 * n + 1).choose n : ℚ)) := by
    simpa [show n + n + 1 = 2 * n + 1 by omega] using hIH
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  calc 1 / ((n : ℚ) + 1) ^ 3 + (aperyS (n + 1) n + aperyT (n + 1) (n + 1)) - aperyS n n
      = (1 / ((n : ℚ) + 1) ^ 3 + aperyS (n + 1) n - aperyS n n) + aperyT (n + 1) (n + 1) := by ring
    _ = (-1 : ℚ) ^ n / (((n : ℚ) + 1) ^ 3 * ((2 * n + 1).choose n : ℚ)) +
        (-1 : ℚ) ^ n / (2 * ((n : ℚ) + 1) ^ 3 * ((2 * n + 2).choose (n + 1) : ℚ)) := by
        rw [hIH', ht]
    _ = 5 * (-1 : ℚ) ^ n / (2 * ((n : ℚ) + 1) ^ 3 * ((2 * n + 2).choose (n + 1) : ℚ)) := by
        rw [hrel]; field_simp [hn1, hpos.ne']; ring

private def remB (n k : ℕ) : ℚ :=
  if k ≤ n then
    5 * (2 * (n : ℚ) + 1) * (-1 : ℚ) ^ (k - 1) * (k : ℚ) * uNK n k /
      ((n : ℚ) * ((n : ℚ) + 1))
  else 0

private def gB (n k : ℕ) : ℚ :=
  gA n k * aperyS n k + remB n k

private lemma gB_eq_zero_of_lt {n k : ℕ} (hk : n < k) : gB n k = 0 := by
  simp [gB, gA_eq_zero_of_lt hk, remB, Nat.not_le.mpr hk]

private def aperyLB (n k : ℕ) : ℚ :=
  ((n : ℚ) + 2) ^ 3 * (uNK (n + 2) k) ^ 2 * aperyS (n + 2) k -
    (34 * ((n : ℚ) + 1) ^ 3 + 51 * ((n : ℚ) + 1) ^ 2 + 27 * ((n : ℚ) + 1) + 5) *
      (uNK (n + 1) k) ^ 2 * aperyS (n + 1) k +
    ((n : ℚ) + 1) ^ 3 * (uNK n k) ^ 2 * aperyS n k +
    (uNK (n + 2) k) ^ 2 - (uNK n k) ^ 2

private lemma aperyLB_telescope (n k : ℕ) :
    aperyLB n k = gB (n + 1) k - (if k = 0 then 0 else gB (n + 1) (k - 1)) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [aperyLB, gB, remB, aperyS_zero, uNK]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_eq_add_one]
    have hA := aperyL_telescope n (j + 1)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hA
    have hS : aperyS (n + 1) j = aperyS (n + 1) (j + 1) - aperyT (n + 1) (j + 1) := by
      linarith [aperyS_succ (n + 1) j]
    have hred :
        aperyLB n (j + 1) - (gB (n + 1) (j + 1) - gB (n + 1) j) =
        ((n : ℚ) + 2) ^ 3 * (uNK (n + 2) (j + 1)) ^ 2 *
            (1 / ((n : ℚ) + 2) ^ 3 + aperyS (n + 2) (j + 1) - aperyS (n + 1) (j + 1)) -
          ((n : ℚ) + 1) ^ 3 * (uNK n (j + 1)) ^ 2 *
            (1 / ((n : ℚ) + 1) ^ 3 + aperyS (n + 1) (j + 1) - aperyS n (j + 1)) -
          gA (n + 1) j * aperyT (n + 1) (j + 1) -
          (remB (n + 1) (j + 1) - remB (n + 1) j) := by
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
      unfold aperyLB gB
      rw [hS]
      unfold aperyL at hA
      have hA' :
          ((n : ℚ) + 2) ^ 3 * (uNK (n + 2) (j + 1)) ^ 2 -
            (34 * ((n : ℚ) + 1) ^ 3 + 51 * ((n : ℚ) + 1) ^ 2 + 27 * ((n : ℚ) + 1) + 5) *
              (uNK (n + 1) (j + 1)) ^ 2 +
            ((n : ℚ) + 1) ^ 3 * (uNK n (j + 1)) ^ 2 =
          gA (n + 1) (j + 1) - gA (n + 1) j := hA
      have hcan2 : ((n : ℚ) + 2) ^ 3 * (uNK (n + 2) (j + 1)) ^ 2 * (1 / ((n : ℚ) + 2) ^ 3) =
          (uNK (n + 2) (j + 1)) ^ 2 := by field_simp [hn2]
      have hcan1 : ((n : ℚ) + 1) ^ 3 * (uNK n (j + 1)) ^ 2 * (1 / ((n : ℚ) + 1) ^ 3) =
          (uNK n (j + 1)) ^ 2 := by field_simp [hn1]
      linear_combination hA' * aperyS (n + 1) (j + 1) - hcan2 + hcan1
    suffices hzero : aperyLB n (j + 1) - (gB (n + 1) (j + 1) - gB (n + 1) j) = 0 by linarith
    rw [hred]
    by_cases hle_n : j + 1 ≤ n
    · -- Case 1: 1 ≤ k ≤ n
      have hsd1 := aperyS_diff (n + 1) (j + 1) (by omega)
      have hsd0 := aperyS_diff n (j + 1) hle_n
      have hp1 := uNK_prev_succ (n + 1) (j + 1) (by omega)
      have hp0 := uNK_prev_succ n (j + 1) hle_n
      have hu2 := uNK_succ_n (n + 1) (j + 1) (by omega)
      have hu0 := uNK_succ_n n (j + 1) hle_n
      have hup := uNK_succ_k (n + 1) j
      set U := uNK (n + 1) (j + 1)
      have hUpos : 0 < U := uNK_pos (by omega)
      have hd1 : (n : ℚ) + 2 - ((j : ℚ) + 1) ≠ 0 := by
        have : (j : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hle_n
        linarith
      have hd2 : (n : ℚ) + 1 + ((j : ℚ) + 1) ≠ 0 := by positivity
      have hd3 : (n : ℚ) + 2 + ((j : ℚ) + 1) ≠ 0 := by positivity
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
      have hk1 : (j : ℚ) + 1 ≠ 0 := by positivity
      have hsd1' : 1 / ((n : ℚ) + 2) ^ 3 + aperyS (n + 2) (j + 1) - aperyS (n + 1) (j + 1) =
          (-1 : ℚ) ^ (j + 1) / (((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 2 + ((j : ℚ) + 1)) * U) := by
        have hden : ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 2 + ((j : ℚ) + 1)) * U =
            ((n : ℚ) + 2) ^ 3 * ((n + 1).choose (j + 1) : ℚ) *
              ((n + 1 + (j + 1) + 1).choose (j + 1) : ℚ) := by
          rw [show n + 1 + (j + 1) + 1 = n + 1 + 1 + (j + 1) by omega]
          push_cast at hp1
          linear_combination ((n : ℚ) + 2) ^ 2 * hp1
        have hsd1'' : 1 / ((n : ℚ) + 2) ^ 3 + aperyS (n + 2) (j + 1) - aperyS (n + 1) (j + 1) =
            (-1 : ℚ) ^ (j + 1) / (((n : ℚ) + 2) ^ 3 * ((n + 1).choose (j + 1) : ℚ) *
              ((n + 1 + (j + 1) + 1).choose (j + 1) : ℚ)) := by
          push_cast at hsd1; linear_combination hsd1
        rw [hsd1'', hden]
      have hsd0' : 1 / ((n : ℚ) + 1) ^ 3 + aperyS (n + 1) (j + 1) - aperyS n (j + 1) =
          (-1 : ℚ) ^ (j + 1) /
            (((n : ℚ) + 1) ^ 2 * ((n : ℚ) + 1 + ((j : ℚ) + 1)) * uNK n (j + 1)) := by
        have hden : ((n : ℚ) + 1) ^ 2 * ((n : ℚ) + 1 + ((j : ℚ) + 1)) * uNK n (j + 1) =
            ((n : ℚ) + 1) ^ 3 * (n.choose (j + 1) : ℚ) *
              ((n + (j + 1) + 1).choose (j + 1) : ℚ) := by
          rw [show n + (j + 1) + 1 = n + 1 + (j + 1) by omega]
          push_cast at hp0
          linear_combination ((n : ℚ) + 1) ^ 2 * hp0
        rw [hden]; exact hsd0
      have ht' : aperyT (n + 1) (j + 1) =
          -((-1 : ℚ) ^ (j + 1) / (2 * ((j : ℚ) + 1) ^ 3 * U)) := by
        unfold aperyT; dsimp only [U, uNK]; push_cast; ring
      have hU2 : uNK (n + 2) (j + 1) =
          ((n : ℚ) + 2 + ((j : ℚ) + 1)) / ((n : ℚ) + 2 - ((j : ℚ) + 1)) * U := by
        push_cast at hu2; field_simp [hd1]; linarith
      have hU0 : uNK n (j + 1) =
          ((n : ℚ) + 1 - ((j : ℚ) + 1)) / ((n : ℚ) + 1 + ((j : ℚ) + 1)) * U := by
        push_cast at hu0; field_simp [hd2]; linarith
      have hUp : uNK (n + 1) j =
          ((j : ℚ) + 1) ^ 2 / (((n : ℚ) + 2 - ((j : ℚ) + 1)) * ((n : ℚ) + 1 + ((j : ℚ) + 1))) * U := by
        push_cast at hup; field_simp [hd1, hd2]; linarith
      rw [hsd1', hsd0', ht']
      simp only [gA, remB, show j + 1 ≤ n + 1 by omega, show j ≤ n + 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [hU2, hU0, hUp]
      cases j with
      | zero =>
        push_cast
        have hd1' : (n : ℚ) + 2 - 1 ≠ 0 := by linarith
        have hd2' : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
        have hd3' : (n : ℚ) + 2 + 1 ≠ 0 := by positivity
        have hns : (n : ℚ) + 1 - 1 ≠ 0 := by
          have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hle_n
          linarith
        field_simp [hUpos.ne', hd1', hd2', hd3', hn1, hn2, hns]
        ring
      | succ i =>
        rw [Nat.add_sub_cancel]
        push_cast
        have hdi1 : (n : ℚ) + 2 - ((i : ℚ) + 1 + 1) ≠ 0 := by
          have : (i : ℚ) + 1 + 1 ≤ (n : ℚ) := by exact_mod_cast hle_n
          linarith
        have hdi2 : (n : ℚ) + 1 + ((i : ℚ) + 1 + 1) ≠ 0 := by positivity
        have hdi3 : (n : ℚ) + 1 + 1 + ((i : ℚ) + 1 + 1) ≠ 0 := by positivity
        have hni1 : (n : ℚ) + 1 ≠ 0 := by positivity
        have hni2 : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
        have hki1 : (i : ℚ) + 1 + 1 ≠ 0 := by positivity
        have hni_sub : (n : ℚ) + 1 - ((i : ℚ) + 1 + 1) ≠ 0 := by
          have : (i : ℚ) + 1 + 1 ≤ (n : ℚ) := by exact_mod_cast hle_n
          linarith
        field_simp [hUpos.ne', hdi1, hdi2, hdi3, hni1, hni2, hki1, hni_sub]
        ring
    · by_cases heq1 : j + 1 = n + 1
      · -- Case 2: k = n + 1
        have hj_eq : j = n := by omega
        subst j
        have hz0 : uNK n (n + 1) = 0 := uNK_eq_zero_of_lt (by omega)
        have hsd1 := aperyS_diff (n + 1) (n + 1) le_rfl
        have hp1 := uNK_prev_succ (n + 1) (n + 1) le_rfl
        have hu2 := uNK_succ_n (n + 1) (n + 1) le_rfl
        have hup := uNK_succ_k (n + 1) n
        set U := uNK (n + 1) (n + 1)
        have hUpos : 0 < U := uNK_pos le_rfl
        have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
        have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
        have hU2 : uNK (n + 2) (n + 1) = (2 * (n : ℚ) + 3) * U := by
          push_cast at hu2; linarith
        have hUp : uNK (n + 1) n = ((n : ℚ) + 1) ^ 2 / (2 * (n : ℚ) + 2) * U := by
          have hd : 2 * (n : ℚ) + 2 ≠ 0 := by positivity
          have hup' : ((n : ℚ) + 1) ^ 2 * U = (2 * (n : ℚ) + 2) * uNK (n + 1) n := by
            push_cast at hup; linarith
          calc uNK (n + 1) n
              = (2 * (n : ℚ) + 2) * uNK (n + 1) n / (2 * (n : ℚ) + 2) := by field_simp [hd]
            _ = ((n : ℚ) + 1) ^ 2 * U / (2 * (n : ℚ) + 2) := by rw [← hup']
            _ = ((n : ℚ) + 1) ^ 2 / (2 * (n : ℚ) + 2) * U := by ring
        have hsd1' : 1 / ((n : ℚ) + 2) ^ 3 + aperyS (n + 2) (n + 1) - aperyS (n + 1) (n + 1) =
            (-1 : ℚ) ^ (n + 1) / (((n : ℚ) + 2) ^ 2 * (2 * (n : ℚ) + 3) * U) := by
          have hden : ((n : ℚ) + 2) ^ 2 * (2 * (n : ℚ) + 3) * U =
              ((n : ℚ) + 2) ^ 3 * ((n + 1).choose (n + 1) : ℚ) *
                ((n + 1 + (n + 1) + 1).choose (n + 1) : ℚ) := by
            rw [show n + 1 + (n + 1) + 1 = n + 1 + 1 + (n + 1) by omega]
            push_cast at hp1; linear_combination ((n : ℚ) + 2) ^ 2 * hp1
          have hsd1'' : 1 / ((n : ℚ) + 2) ^ 3 + aperyS (n + 2) (n + 1) - aperyS (n + 1) (n + 1) =
              (-1 : ℚ) ^ (n + 1) / (((n : ℚ) + 2) ^ 3 * ((n + 1).choose (n + 1) : ℚ) *
                ((n + 1 + (n + 1) + 1).choose (n + 1) : ℚ)) := by
            push_cast at hsd1; linear_combination hsd1
          rw [hsd1'', hden]
        have ht' : aperyT (n + 1) (n + 1) =
            -((-1 : ℚ) ^ (n + 1) / (2 * ((n : ℚ) + 1) ^ 3 * U)) := by
          unfold aperyT; dsimp only [U, uNK]; push_cast; ring
        rw [hz0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, sub_zero]
        rw [hsd1', ht']
        simp only [gA, remB, le_rfl, show n ≤ n + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        rw [hU2, hUp]
        cases n with
        | zero =>
          push_cast; field_simp [hUpos.ne']; ring
        | succ m =>
          rw [Nat.add_sub_cancel]
          push_cast
          have h1 : (m : ℚ) + 1 + 1 ≠ 0 := by positivity
          have h2 : (m : ℚ) + 1 + 1 + 1 ≠ 0 := by positivity
          have h3 : 2 * ((m : ℚ) + 1) + 3 ≠ 0 := by positivity
          have h4 : 2 * ((m : ℚ) + 1) + 2 ≠ 0 := by positivity
          have h5 : 2 * ((m : ℚ) + 1 + 1) + 3 ≠ 0 := by positivity
          field_simp [hUpos.ne', h1, h2, h3, h4, h5]
          ring
      · by_cases heq2 : j + 1 = n + 2
        · -- Case 3: k = n + 2
          have hj_eq : j = n + 1 := by omega
          subst j
          have hz1 : uNK (n + 1) (n + 2) = 0 := uNK_eq_zero_of_lt (by omega)
          have hz0 : uNK n (n + 2) = 0 := uNK_eq_zero_of_lt (by omega)
          have hsd := aperyS_diff_diag (n + 1)
          have hdj := uNK_diag_succ (n + 1)
          set U := uNK (n + 1) (n + 1)
          have hUpos : 0 < U := uNK_pos le_rfl
          have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
          have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
          have h2n3 : 2 * (n : ℚ) + 3 ≠ 0 := by positivity
          have hU2 : uNK (n + 2) (n + 2) = 2 * (2 * (n : ℚ) + 3) / ((n : ℚ) + 2) * U := by
            push_cast at hdj; field_simp [hn2]; linarith
          have hbin : ((2 * (n + 1) + 2).choose (n + 2) : ℚ) = uNK (n + 2) (n + 2) := by
            rw [uNK_diag_eq, show 2 * (n + 2) = 2 * (n + 1) + 2 by omega]
          have hsd' : 1 / ((n : ℚ) + 2) ^ 3 + aperyS (n + 2) (n + 2) - aperyS (n + 1) (n + 2) =
              5 * (-1 : ℚ) ^ (n + 1) / (2 * ((n : ℚ) + 2) ^ 3 * uNK (n + 2) (n + 2)) := by
            rw [hbin] at hsd
            push_cast at hsd
            linear_combination hsd
          have ht0 : aperyT (n + 1) (n + 2) = 0 := by simp [aperyT]
          rw [hz0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, sub_zero, ht0, mul_zero, sub_zero]
          rw [hsd']
          simp only [remB, show ¬ n + 2 ≤ n + 1 by omega, le_rfl, ↓reduceIte, zero_sub,
            Nat.add_sub_cancel]
          rw [hU2]
          push_cast
          field_simp [hUpos.ne', hn1, hn2, h2n3]
          ring
        · -- Case 4: k > n + 2
          have h1 : n + 2 < j + 1 := by omega
          have h3 : n < j + 1 := by omega
          have h4 : n + 1 < j := by omega
          simp [uNK_eq_zero_of_lt h1, uNK_eq_zero_of_lt h3, gA_eq_zero_of_lt h4, remB,
            show ¬ j + 1 ≤ n + 1 by omega, show ¬ j ≤ n + 1 by omega]

lemma aperyB_rec (n : ℕ) (hn : 1 ≤ n) : aperyRecAt aperyB n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hH1 : harmonic3 (m + 2) = harmonic3 (m + 1) + 1 / ((m : ℚ) + 2) ^ 3 := by
    unfold harmonic3
    rw [show Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    push_cast; ring
  have hH0 : harmonic3 m = harmonic3 (m + 1) - 1 / ((m : ℚ) + 1) ^ 3 := by
    have : harmonic3 (m + 1) = harmonic3 m + 1 / ((m : ℚ) + 1) ^ 3 := by
      unfold harmonic3
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      push_cast; ring
    linarith
  have hrewB : ∀ r : ℕ, r ≤ m + 2 →
      aperyB r = ∑ k ∈ Finset.range (m + 3), (uNK r k) ^ 2 * (harmonic3 r + aperyS r k) := by
    intro r hr
    unfold aperyB
    simp_rw [aperyCoeff_eq_uNK_sq]
    apply Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ m + 3))
    intro k _ hk
    have : r < k := by simp only [Finset.mem_range] at hk; omega
    simp [uNK_eq_zero_of_lt this]
  have hrewA : ∀ r : ℕ, r ≤ m + 2 →
      aperyA r = ∑ k ∈ Finset.range (m + 3), (uNK r k) ^ 2 := by
    intro r hr
    unfold aperyA
    simp_rw [aperyCoeff_eq_uNK_sq]
    apply Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ m + 3))
    intro k _ hk
    have : r < k := by simp only [Finset.mem_range] at hk; omega
    simp [uNK_eq_zero_of_lt this]
  have hA := aperyA_rec (m + 1) (by omega)
  unfold aperyRecAt at hA ⊢
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hA ⊢
  rw [show m + 1 + 1 = m + 2 by omega] at hA ⊢
  rw [hrewB (m + 2) le_rfl, hrewB (m + 1) (by omega), hrewB m (by omega)]
  rw [hrewA (m + 2) le_rfl, hrewA (m + 1) (by omega), hrewA m (by omega)] at hA
  have hcomb :
      ((m + 1 : ℕ) + 1 : ℚ) ^ 3 *
          ∑ k ∈ Finset.range (m + 3), (uNK (m + 2) k) ^ 2 * (harmonic3 (m + 2) + aperyS (m + 2) k) -
        (34 * ((m + 1 : ℕ) : ℚ) ^ 3 + 51 * ((m + 1 : ℕ) : ℚ) ^ 2 +
          27 * ((m + 1 : ℕ) : ℚ) + 5) *
          ∑ k ∈ Finset.range (m + 3), (uNK (m + 1) k) ^ 2 * (harmonic3 (m + 1) + aperyS (m + 1) k) +
        ((m + 1 : ℕ) : ℚ) ^ 3 *
          ∑ k ∈ Finset.range (m + 3), (uNK m k) ^ 2 * (harmonic3 m + aperyS m k) =
      harmonic3 (m + 1) *
          (((m + 1 : ℕ) + 1 : ℚ) ^ 3 * ∑ k ∈ Finset.range (m + 3), (uNK (m + 2) k) ^ 2 -
            (34 * ((m + 1 : ℕ) : ℚ) ^ 3 + 51 * ((m + 1 : ℕ) : ℚ) ^ 2 +
              27 * ((m + 1 : ℕ) : ℚ) + 5) * ∑ k ∈ Finset.range (m + 3), (uNK (m + 1) k) ^ 2 +
            ((m + 1 : ℕ) : ℚ) ^ 3 * ∑ k ∈ Finset.range (m + 3), (uNK m k) ^ 2) +
        ∑ k ∈ Finset.range (m + 3), aperyLB m k := by
    rw [hH1, hH0]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    have hn1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hn2 : (m : ℚ) + 2 ≠ 0 := by positivity
    unfold aperyLB
    push_cast
    field_simp [hn1, hn2]
    ring
  rw [hcomb, hA, mul_zero, zero_add]
  simp_rw [aperyLB_telescope m]
  rw [sum_telescope (gB (m + 1)) (m + 2)]
  exact gB_eq_zero_of_lt (by omega)

/-! ### Part 4: Initial values, Casoratian, monotonicity, solution space -/

lemma apery_inits : aperyA 0 = 1 ∧ aperyA 1 = 5 ∧ aperyB 0 = 0 ∧ aperyB 1 = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [aperyA, aperyCoeff, Finset.sum_range_succ]
  · norm_num [aperyA, aperyCoeff, Finset.sum_range_succ]
  · norm_num [aperyB, aperyCoeff, harmonic3, aperyS, Finset.sum_range_succ]
  · norm_num [aperyB, aperyCoeff, harmonic3, aperyS, Finset.sum_range_succ]

lemma aperyA_pos (n : ℕ) : 0 < aperyA n := by
  unfold aperyA
  apply Finset.sum_pos
  · intro k hk
    have : k ≤ n := by simp only [Finset.mem_range] at hk; omega
    have h := uNK_pos this
    rw [aperyCoeff_eq_uNK_sq]; positivity
  · exact ⟨0, by simp⟩

lemma apery_casoratian (n : ℕ) :
    aperyA n * aperyB (n + 1) - aperyA (n + 1) * aperyB n = 6 / ((n : ℚ) + 1) ^ 3 := by
  induction n with
  | zero =>
    obtain ⟨hA0, hA1, hB0, hB1⟩ := apery_inits
    rw [hA0, hA1, hB0, hB1]; norm_num
  | succ m ih =>
    have hA := aperyA_rec (m + 1) (by omega)
    have hB := aperyB_rec (m + 1) (by omega)
    unfold aperyRecAt at hA hB
    simp only [Nat.add_sub_cancel] at hA hB
    have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℚ) + 2 ≠ 0 := by positivity
    have hstep :
        ((m : ℚ) + 2) ^ 3 * (aperyA (m + 1) * aperyB (m + 2) - aperyA (m + 2) * aperyB (m + 1)) =
        ((m : ℚ) + 1) ^ 3 * (aperyA m * aperyB (m + 1) - aperyA (m + 1) * aperyB m) := by
      push_cast at hA hB
      linear_combination aperyA (m + 1) * hB - aperyB (m + 1) * hA
    push_cast at ih ⊢
    have h6 : ((m : ℚ) + 1) ^ 3 *
        (aperyA m * aperyB (m + 1) - aperyA (m + 1) * aperyB m) = 6 := by
      rw [ih]; field_simp [h1]
    rw [h6] at hstep
    field_simp [h2]
    linarith

lemma apery_ratio_sum (n : ℕ) :
    aperyB n / aperyA n =
      6 * ∑ k ∈ Finset.range n, 1 / (((k : ℚ) + 1) ^ 3 * aperyA k * aperyA (k + 1)) := by
  induction n with
  | zero =>
    simp [apery_inits.2.2.1]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    have h0 : aperyA n ≠ 0 := (aperyA_pos n).ne'
    have h1 : aperyA (n + 1) ≠ 0 := (aperyA_pos (n + 1)).ne'
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    have hc := apery_casoratian n
    field_simp [h0, h1, hn]
    have hc' : (aperyA n * aperyB (n + 1) - aperyA (n + 1) * aperyB n) * ((n : ℚ) + 1) ^ 3 = 6 := by
      rw [hc]; field_simp [hn]
    linarith

lemma apery_ratio_strictMono : StrictMono (fun n => aperyB n / aperyA n) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h0 : aperyA n ≠ 0 := (aperyA_pos n).ne'
  have h1 : aperyA (n + 1) ≠ 0 := (aperyA_pos (n + 1)).ne'
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  have hdiff : aperyB (n + 1) / aperyA (n + 1) - aperyB n / aperyA n =
      6 / (((n : ℚ) + 1) ^ 3 * aperyA n * aperyA (n + 1)) := by
    have hc := apery_casoratian n
    field_simp [h0, h1, hn]
    have hc' : (aperyA n * aperyB (n + 1) - aperyA (n + 1) * aperyB n) * ((n : ℚ) + 1) ^ 3 = 6 := by
      rw [hc]; field_simp [hn]
    linarith
  have hpos : 0 < 6 / (((n : ℚ) + 1) ^ 3 * aperyA n * aperyA (n + 1)) := by
    have := aperyA_pos n; have := aperyA_pos (n + 1); positivity
  linarith

lemma apery_sol_basis (u : ℕ → ℚ) (hu : ∀ n : ℕ, 1 ≤ n → aperyRecAt u n) :
    ∀ n : ℕ, u n = u 0 * aperyA n + ((u 1 - 5 * u 0) / 6) * aperyB n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [apery_inits.1, apery_inits.2.2.1]
    | 1 => simp [apery_inits.2.1, apery_inits.2.2.2]; ring
    | m + 2 =>
      have hU := hu (m + 1) (by omega)
      have hA := aperyA_rec (m + 1) (by omega)
      have hB := aperyB_rec (m + 1) (by omega)
      unfold aperyRecAt at hU hA hB
      simp only [Nat.add_sub_cancel] at hU hA hB
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hd : (((m + 1 : ℕ) : ℚ) + 1) ^ 3 ≠ 0 := by positivity
      have hlin :
          (((m + 1 : ℕ) : ℚ) + 1) ^ 3 *
            (u (m + 2) - (u 0 * aperyA (m + 2) + ((u 1 - 5 * u 0) / 6) * aperyB (m + 2))) = 0 := by
        rw [hm1, hm0] at hU
        linear_combination hU - u 0 * hA - ((u 1 - 5 * u 0) / 6) * hB
      rcases mul_eq_zero.mp hlin with h | h
      · exact (hd h).elim
      · linarith

lemma apery_sol_unique (u : ℕ → ℚ) (hu : ∀ n : ℕ, aperyRecAt u n) :
    ∀ n : ℕ, u n = u 0 * aperyA n := by
  have h0 := hu 0
  unfold aperyRecAt at h0
  simp only [Nat.cast_zero, zero_add, one_pow, one_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero] at h0
  have hu1 : u 1 - 5 * u 0 = 0 := by linarith
  intro n
  have hb := apery_sol_basis u (fun m _ => hu m) n
  rw [hu1] at hb; simpa using hb

/-! ### Part 5: Denominator theorem `d_n^3 * B_n ∈ ℤ` -/

private lemma partial_frac_choose (a b : ℕ) :
    ∑ j ∈ Finset.range (b + 1),
        (-1 : ℚ) ^ j * (b.choose j : ℚ) / ((a : ℚ) + 1 + (j : ℚ)) =
      1 / (((a : ℚ) + 1) * ((a + 1 + b).choose (a + 1) : ℚ)) := by
  induction b generalizing a with
  | zero =>
    simp
  | succ b ih =>
    have hsplit :
        ∑ j ∈ Finset.range (b + 2),
          (-1 : ℚ) ^ j * ((b + 1).choose j : ℚ) / ((a : ℚ) + 1 + (j : ℚ)) =
        ∑ j ∈ Finset.range (b + 1),
          (-1 : ℚ) ^ j * (b.choose j : ℚ) / ((a : ℚ) + 1 + (j : ℚ)) -
        ∑ j ∈ Finset.range (b + 1),
          (-1 : ℚ) ^ j * (b.choose j : ℚ) / ((a : ℚ) + 2 + (j : ℚ)) := by
      rw [Finset.sum_range_succ' _ (b + 1)]
      have h1 : ∀ j ∈ Finset.range (b + 1),
          (-1 : ℚ) ^ (j + 1) * ((b + 1).choose (j + 1) : ℚ) / ((a : ℚ) + 1 + ((j : ℚ) + 1)) =
          (-1 : ℚ) ^ (j + 1) * (b.choose (j + 1) : ℚ) / ((a : ℚ) + 1 + ((j : ℚ) + 1)) -
          (-1 : ℚ) ^ j * (b.choose j : ℚ) / ((a : ℚ) + 2 + (j : ℚ)) := by
        intro j _
        rw [Nat.choose_succ_succ]; push_cast; ring
      have hcongr :
          ∑ j ∈ Finset.range (b + 1),
            (-1 : ℚ) ^ (j + 1) * ((b + 1).choose (j + 1) : ℚ) / ((a : ℚ) + 1 + ((j + 1 : ℕ) : ℚ)) =
          ∑ j ∈ Finset.range (b + 1),
            ((-1 : ℚ) ^ (j + 1) * (b.choose (j + 1) : ℚ) / ((a : ℚ) + 1 + ((j : ℚ) + 1)) -
              (-1 : ℚ) ^ j * (b.choose j : ℚ) / ((a : ℚ) + 2 + (j : ℚ))) := by
        apply Finset.sum_congr rfl; intro j hj
        push_cast; exact h1 j hj
      rw [hcongr, Finset.sum_sub_distrib]
      have htail :
          ∑ j ∈ Finset.range (b + 1),
            (-1 : ℚ) ^ (j + 1) * (b.choose (j + 1) : ℚ) / ((a : ℚ) + 1 + ((j : ℚ) + 1)) +
          (1 : ℚ) / ((a : ℚ) + 1) =
          ∑ j ∈ Finset.range (b + 1),
            (-1 : ℚ) ^ j * (b.choose j : ℚ) / ((a : ℚ) + 1 + (j : ℚ)) := by
        rw [Finset.sum_range_succ _ b, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self b)]
        rw [Finset.sum_range_succ' _ b]
        simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, pow_zero, Nat.choose_zero_right,
          Nat.cast_one, Nat.cast_add]
        ring
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, add_zero, mul_one]
      have htail' :
          ∑ j ∈ Finset.range (b + 1),
            (-1 : ℚ) ^ (j + 1) * (b.choose (j + 1) : ℚ) / ((a : ℚ) + 1 + ((j : ℚ) + 1)) +
          (1 : ℚ) / ((a : ℚ) + 1) =
          ∑ j ∈ Finset.range (b + 1),
            (-1 : ℚ) ^ j * (b.choose j : ℚ) / ((a : ℚ) + 1 + (j : ℚ)) := by
        simpa [one_mul] using htail
      linarith
    rw [hsplit, ih a]
    have hih2 :
        ∑ j ∈ Finset.range (b + 1),
          (-1 : ℚ) ^ j * (b.choose j : ℚ) / ((a : ℚ) + 2 + (j : ℚ)) =
        1 / (((a : ℚ) + 2) * ((a + 2 + b).choose (a + 2) : ℚ)) := by
      have h := ih (a + 1)
      push_cast at h
      simpa [add_assoc, show (1 : ℚ) + 1 = 2 by norm_num,
        show a + 1 + 1 = a + 2 by omega] using h
    rw [hih2]
    have c1 : ((a + 2 + b).choose (a + 2) : ℚ) * ((a : ℚ) + 2) =
        ((a + 2 + b).choose (a + 1) : ℚ) * ((b : ℚ) + 1) := by
      have h := Nat.choose_succ_right_eq (a + 2 + b) (a + 1)
      have hsub : a + 2 + b - (a + 1) = b + 1 := by omega
      rw [hsub] at h
      have hq : ((a + 2 + b).choose (a + 2) : ℚ) * ((a + 2 : ℕ) : ℚ) =
          ((a + 2 + b).choose (a + 1) : ℚ) * ((b + 1 : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at hq; exact hq
    have c2 : ((a + 1 + b).choose (a + 1) : ℚ) * ((a : ℚ) + 2 + (b : ℚ)) =
        ((a + 2 + b).choose (a + 1) : ℚ) * ((b : ℚ) + 1) := by
      have hnat := choose_mul_sub_eq (a + 1 + b) (a + 1) (by omega)
      have hsub : a + 1 + b + 1 - (a + 1) = b + 1 := by omega
      rw [hsub, show a + 1 + b + 1 = a + 2 + b by omega] at hnat
      have hq : ((a + 1 + b).choose (a + 1) : ℚ) * ((a + 2 + b : ℕ) : ℚ) =
          ((a + 2 + b).choose (a + 1) : ℚ) * ((b + 1 : ℕ) : ℚ) := by
        exact_mod_cast hnat.symm
      push_cast at hq; exact hq
    set C := ((a + 2 + b).choose (a + 1) : ℚ)
    have hC : 0 < C := by dsimp only [C]; exact_mod_cast Nat.choose_pos (by omega : a + 1 ≤ a + 2 + b)
    have ha1 : (a : ℚ) + 1 ≠ 0 := by positivity
    have ha2 : (a : ℚ) + 2 ≠ 0 := by positivity
    have hb1 : (b : ℚ) + 1 ≠ 0 := by positivity
    have hab : (a : ℚ) + 2 + (b : ℚ) ≠ 0 := by positivity
    have e1 : ((a + 1 + b).choose (a + 1) : ℚ) = C * ((b : ℚ) + 1) / ((a : ℚ) + 2 + (b : ℚ)) := by
      field_simp [hab]; linarith
    have e2 : ((a + 2 + b).choose (a + 2) : ℚ) = C * ((b : ℚ) + 1) / ((a : ℚ) + 2) := by
      field_simp [ha2]; linarith
    rw [e1, e2, show a + 1 + (b + 1) = a + 2 + b by omega]
    change 1 / (((a : ℚ) + 1) * (C * ((b : ℚ) + 1) / ((a : ℚ) + 2 + (b : ℚ)))) -
        1 / (((a : ℚ) + 2) * (C * ((b : ℚ) + 1) / ((a : ℚ) + 2))) =
      1 / (((a : ℚ) + 1) * C)
    field_simp [hC.ne', ha1, ha2, hb1, hab]
    ring

private lemma lcm_div_mul_choose (n k m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) (hkn : k ≤ n) :
    ∃ z : ℤ, (lcmUpTo n : ℚ) / ((m : ℚ) * (k.choose m : ℚ)) = (z : ℚ) := by
  have hpf := partial_frac_choose (m - 1) (k - m)
  have heq1 : m - 1 + 1 = m := by omega
  have heq2 : m + (k - m) = k := by omega
  rw [heq1, heq2] at hpf
  refine ⟨∑ j ∈ Finset.range (k - m + 1),
    (-1 : ℤ) ^ j * ((k - m).choose j : ℤ) * ((lcmUpTo n / (m + j) : ℕ) : ℤ), ?_⟩
  have hcast : (m - 1 : ℕ) + 1 = (m : ℚ) := by exact_mod_cast heq1
  rw [show ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) by
    rw [Nat.cast_sub hm]; push_cast; ring] at hpf
  have hgoal : (lcmUpTo n : ℚ) / ((m : ℚ) * (k.choose m : ℚ)) =
      (lcmUpTo n : ℚ) * (1 / ((m : ℚ) * (k.choose m : ℚ))) := by ring
  rw [hgoal, ← hpf, Finset.mul_sum]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ k - m := by simp only [Finset.mem_range] at hj; omega
  have hmem : m + j ∈ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc]; omega
  have hdvd : m + j ∣ lcmUpTo n := Finset.dvd_lcm hmem
  have hdiv : (lcmUpTo n : ℚ) = ((lcmUpTo n / (m + j) : ℕ) : ℚ) * ((m + j : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hdvd).symm
  have hne : (m : ℚ) + (j : ℚ) ≠ 0 := by positivity
  have hdiv' : ((lcmUpTo n / (m + j) : ℕ) : ℚ) = (lcmUpTo n : ℚ) / ((m : ℚ) + (j : ℚ)) := by
    field_simp [hne]; push_cast at hdiv; linarith
  rw [hdiv']
  field_simp [hne]

private lemma choose_prod_factor (n k : ℕ) (hk : k ≤ n) :
    n.choose k * (n + k).choose k = (2 * k).choose k * (n + k).choose (2 * k) := by
  have h := Nat.choose_mul (n := n + k) (k := 2 * k) (s := k) (by omega)
  have hsub : n + k - k = n := by omega
  have hsub2 : 2 * k - k = k := by omega
  rw [hsub, hsub2] at h
  linarith

private lemma two_dvd_uNK_nat (n k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    2 ∣ n.choose k * (n + k).choose k := by
  rw [choose_prod_factor n k hk]
  apply dvd_mul_of_dvd_left
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hs := Nat.choose_succ_succ (2 * j + 1) j
  have hsym : (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j := by
    rw [Nat.choose_symm_of_eq_add (by omega : 2 * j + 1 = j + (j + 1))]
  refine ⟨(2 * j + 1).choose j, ?_⟩
  rw [Nat.succ_eq_add_one] at hs
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
  rw [hsym] at hs; omega

private lemma apery_choose_ratio (n k m : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) :
    (aperyCoeff n k : ℚ) / ((n.choose m : ℚ) * ((n + m).choose m : ℚ)) =
      (n.choose k : ℚ) * ((n + k).choose k : ℚ) *
        ((n - m).choose (k - m) : ℚ) * ((n + k).choose (k - m) : ℚ) /
        ((k.choose m : ℚ) ^ 2) := by
  have h1 : n.choose k * k.choose m = n.choose m * (n - m).choose (k - m) :=
    Nat.choose_mul (n := n) (k := k) (s := m) hmk
  have h2 : (n + k).choose k * k.choose m = (n + m).choose m * (n + k).choose (k - m) := by
    -- Use factorial identity directly
    have hf1 : (n + k).choose k * k.factorial * n.factorial = (n + k).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + k)
      have hsub : n + k - k = n := by omega
      rw [hsub] at this; exact this
    have hf2 : k.choose m * m.factorial * (k - m).factorial = k.factorial :=
      Nat.choose_mul_factorial_mul_factorial hmk
    have hf3 : (n + m).choose m * m.factorial * n.factorial = (n + m).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n + m)
      have hsub : n + m - m = n := by omega
      rw [hsub] at this; exact this
    have hf4 : (n + k).choose (k - m) * (k - m).factorial * (n + m).factorial = (n + k).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : k - m ≤ n + k)
      have hsub : n + k - (k - m) = n + m := by omega
      rw [hsub] at this; exact this
    have hmul :
        ((n + k).choose k * k.choose m) * (m.factorial * (k - m).factorial * n.factorial) =
        ((n + m).choose m * (n + k).choose (k - m)) * (m.factorial * (k - m).factorial * n.factorial) := by
      calc ((n + k).choose k * k.choose m) * (m.factorial * (k - m).factorial * n.factorial)
          = (n + k).choose k * (k.choose m * m.factorial * (k - m).factorial) * n.factorial := by ring
        _ = (n + k).choose k * k.factorial * n.factorial := by rw [hf2]
        _ = (n + k).factorial := hf1
        _ = (n + k).choose (k - m) * (k - m).factorial * (n + m).factorial := hf4.symm
        _ = (n + k).choose (k - m) * (k - m).factorial *
              ((n + m).choose m * m.factorial * n.factorial) := by rw [hf3]
        _ = ((n + m).choose m * (n + k).choose (k - m)) *
              (m.factorial * (k - m).factorial * n.factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
  have hq1 : (n.choose k : ℚ) * (k.choose m : ℚ) =
      (n.choose m : ℚ) * ((n - m).choose (k - m) : ℚ) := by exact_mod_cast h1
  have hq2 : ((n + k).choose k : ℚ) * (k.choose m : ℚ) =
      ((n + m).choose m : ℚ) * ((n + k).choose (k - m) : ℚ) := by exact_mod_cast h2
  have hp1 : (0 : ℚ) < (n.choose m : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hp2 : (0 : ℚ) < ((n + m).choose m : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hp3 : (0 : ℚ) < (k.choose m : ℚ) := by exact_mod_cast Nat.choose_pos hmk
  unfold aperyCoeff; push_cast
  field_simp [hp1.ne', hp2.ne', hp3.ne']
  calc (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) ^ 2 * (k.choose m : ℚ) ^ 2
      = (n.choose k : ℚ) * ((n + k).choose k : ℚ) *
          ((n.choose k : ℚ) * (k.choose m : ℚ)) *
          (((n + k).choose k : ℚ) * (k.choose m : ℚ)) := by ring
    _ = (n.choose k : ℚ) * ((n + k).choose k : ℚ) *
          ((n.choose m : ℚ) * ((n - m).choose (k - m) : ℚ)) *
          (((n + m).choose m : ℚ) * ((n + k).choose (k - m) : ℚ)) := by rw [hq1, hq2]
    _ = (n.choose k : ℚ) * ((n + k).choose k : ℚ) *
          ((n - m).choose (k - m) : ℚ) * ((n + k).choose (k - m) : ℚ) *
          ((n.choose m : ℚ) * ((n + m).choose m : ℚ)) := by ring
  ring

lemma aperyB_denom (n : ℕ) :
    ∃ z : ℤ, (lcmUpTo n : ℚ) ^ 3 * aperyB n = (z : ℚ) := by
  have hH : ∃ z : ℤ, (lcmUpTo n : ℚ) ^ 3 * harmonic3 n = (z : ℚ) := by
    refine ⟨∑ m ∈ Finset.Icc 1 n, ((lcmUpTo n / m : ℕ) : ℤ) ^ 3, ?_⟩
    unfold harmonic3
    rw [Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro m hm
    have hdvd : m ∣ lcmUpTo n := Finset.dvd_lcm hm
    have hdiv : (lcmUpTo n : ℚ) = ((lcmUpTo n / m : ℕ) : ℚ) * (m : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    have hne : (m : ℚ) ≠ 0 := by
      have : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      positivity
    rw [hdiv]; field_simp [hne]; exact_mod_cast rfl
  have hS : ∀ k ∈ Finset.range (n + 1),
      ∃ z : ℤ, (lcmUpTo n : ℚ) ^ 3 * (aperyCoeff n k : ℚ) * aperyS n k = (z : ℚ) := by
    intro k hk
    have hkn : k ≤ n := by simp only [Finset.mem_range] at hk; omega
    have hterm : ∀ m ∈ Finset.Icc 1 k,
        ∃ z : ℤ, (lcmUpTo n : ℚ) ^ 3 * (aperyCoeff n k : ℚ) * aperyT n m = (z : ℚ) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
      have h2dvd := two_dvd_uNK_nat n k (by omega) hkn
      obtain ⟨q2, hq2⟩ := h2dvd
      obtain ⟨zq, hzq⟩ := lcm_div_mul_choose n k m hm1 hmk hkn
      have hmdvd : m ∣ lcmUpTo n := Finset.dvd_lcm (by simp only [Finset.mem_Icc]; omega)
      refine ⟨-((-1 : ℤ) ^ m * (q2 : ℤ) * ((n - m).choose (k - m) : ℤ) *
        ((n + k).choose (k - m) : ℤ) * ((lcmUpTo n / m : ℕ) : ℤ) * zq ^ 2), ?_⟩
      have hrat := apery_choose_ratio n k m hmk hkn
      have hdivm : (lcmUpTo n : ℚ) = ((lcmUpTo n / m : ℕ) : ℚ) * (m : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hmdvd).symm
      have hq2' : (n.choose k : ℚ) * ((n + k).choose k : ℚ) = 2 * (q2 : ℚ) := by
        exact_mod_cast hq2
      have hmc : (m : ℚ) ≠ 0 := by positivity
      have hkc : (k.choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmk).ne'
      have hzq' : (lcmUpTo n : ℚ) = (zq : ℚ) * ((m : ℚ) * (k.choose m : ℚ)) := by
        field_simp [hmc, hkc] at hzq; linarith
      unfold aperyT
      have hrew :
          (lcmUpTo n : ℚ) ^ 3 * (aperyCoeff n k : ℚ) *
            -((-1 : ℚ) ^ m / (2 * (m : ℚ) ^ 3 * (n.choose m : ℚ) * ((n + m).choose m : ℚ))) =
          -((lcmUpTo n : ℚ) ^ 3 * (-1 : ℚ) ^ m / (2 * (m : ℚ) ^ 3) *
            ((aperyCoeff n k : ℚ) / ((n.choose m : ℚ) * ((n + m).choose m : ℚ)))) := by ring
      rw [hrew, hrat, hq2']
      have hpow : (lcmUpTo n : ℚ) ^ 3 =
          ((lcmUpTo n / m : ℕ) : ℚ) * (m : ℚ) *
            ((zq : ℚ) * ((m : ℚ) * (k.choose m : ℚ))) ^ 2 := by
        calc (lcmUpTo n : ℚ) ^ 3 = (lcmUpTo n : ℚ) * (lcmUpTo n : ℚ) ^ 2 := by ring
          _ = (((lcmUpTo n / m : ℕ) : ℚ) * (m : ℚ)) * (lcmUpTo n : ℚ) ^ 2 := by
                exact congrArg (· * (lcmUpTo n : ℚ) ^ 2) hdivm
          _ = (((lcmUpTo n / m : ℕ) : ℚ) * (m : ℚ)) *
                ((zq : ℚ) * ((m : ℚ) * (k.choose m : ℚ))) ^ 2 := by rw [← hzq']
      rw [hpow]
      have hdivm' : ((lcmUpTo n / m : ℕ) : ℚ) = (lcmUpTo n : ℚ) / (m : ℚ) := by
        field_simp [hmc]; linarith
      simp only [Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_natCast]
      rw [hdivm']
      field_simp [hmc, hkc]
    rw [aperyS_eq_sum_aperyT, Finset.mul_sum]
    choose f hf using fun m : ℕ => fun hm : m ∈ Finset.Icc 1 k => hterm m hm
    refine ⟨∑ m ∈ Finset.Icc 1 k, if hm : m ∈ Finset.Icc 1 k then f m hm else 0, ?_⟩
    push_cast
    apply Finset.sum_congr rfl
    intro m hm
    simp [hm, hf m hm]
  obtain ⟨zH, hzH⟩ := hH
  choose f hf using fun k : ℕ => fun hk : k ∈ Finset.range (n + 1) => hS k hk
  refine ⟨zH * (∑ k ∈ Finset.range (n + 1), (aperyCoeff n k : ℤ)) +
    ∑ k ∈ Finset.range (n + 1), if hk : k ∈ Finset.range (n + 1) then f k hk else 0, ?_⟩
  unfold aperyB
  rw [Finset.mul_sum]
  have hsplit :
      ∑ k ∈ Finset.range (n + 1),
        (lcmUpTo n : ℚ) ^ 3 * ((aperyCoeff n k : ℚ) * (harmonic3 n + aperyS n k)) =
      (lcmUpTo n : ℚ) ^ 3 * harmonic3 n * ∑ k ∈ Finset.range (n + 1), (aperyCoeff n k : ℚ) +
      ∑ k ∈ Finset.range (n + 1),
        (lcmUpTo n : ℚ) ^ 3 * (aperyCoeff n k : ℚ) * aperyS n k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hsplit, hzH]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp [hk, hf k hk]

/-! ### Part 6: Power series differential equations `P A = 0`, `Q α = 0`, `P B = 6 X`, `Q β = 6 X` -/

private lemma coeff_eulerD (f : ℚ⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (eulerD f) = (k : ℚ) * PowerSeries.coeff k f := by
  unfold eulerD
  cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast; ring

private lemma coeff_eulerD1 (f : ℚ⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (eulerD1 f) = ((k : ℚ) + 1) * PowerSeries.coeff k f := by
  unfold eulerD1
  rw [map_add, coeff_eulerD]; ring

private lemma coeff_X_mul_gen (f : ℚ⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * f) =
      if k = 0 then 0 else PowerSeries.coeff (k - 1) f := by
  cases k with
  | zero => simp
  | succ k => simp [PowerSeries.coeff_succ_X_mul]

private lemma coeff_X_sq_mul_gen (f : ℚ⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X ^ 2 * f) =
      if k < 2 then 0 else PowerSeries.coeff (k - 2) f := by
  cases k with
  | zero => simp [sq, mul_assoc]
  | succ k =>
    cases k with
    | zero => simp [sq, mul_assoc, PowerSeries.coeff_succ_X_mul]
    | succ k => simp [sq, mul_assoc, PowerSeries.coeff_succ_X_mul]

private lemma coeff_opP (u : ℕ → ℚ) (k : ℕ) :
    PowerSeries.coeff k (opP (PowerSeries.mk u)) =
      (k : ℚ) ^ 3 * u k -
        (if k = 0 then 0 else
          (34 * ((k - 1 : ℕ) : ℚ) ^ 3 + 51 * ((k - 1 : ℕ) : ℚ) ^ 2 +
            27 * ((k - 1 : ℕ) : ℚ) + 5) * u (k - 1)) +
        (if k < 2 then 0 else (((k - 2 : ℕ) : ℚ) + 1) ^ 3 * u (k - 2)) := by
  unfold opP
  rw [map_add, map_sub, coeff_X_mul_gen, coeff_X_sq_mul_gen]
  cases k with
  | zero =>
    simp [coeff_eulerD]
  | succ k =>
    cases k with
    | zero =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, show 1 < 2 by omega, Nat.add_sub_cancel]
      simp only [map_add]
      simp only [map_nsmul]
      simp only [coeff_eulerD, PowerSeries.coeff_mk, nsmul_eq_mul]
      push_cast; ring
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ k + 2 < 2 by omega, Nat.add_sub_cancel]
      simp only [map_add]
      simp only [map_nsmul]
      simp only [coeff_eulerD, coeff_eulerD1, PowerSeries.coeff_mk, nsmul_eq_mul]
      push_cast; ring

private lemma coeff_opQ (u : ℕ → ℚ) (k : ℕ) :
    PowerSeries.coeff k (opQ (PowerSeries.mk u)) =
      (k : ℚ) ^ 4 * u k -
        (if k = 0 then 0 else
          (34 * ((k - 1 : ℕ) : ℚ) ^ 3 + 51 * ((k - 1 : ℕ) : ℚ) ^ 2 +
            27 * ((k - 1 : ℕ) : ℚ) + 5) * u (k - 1)) +
        (if k < 2 then 0 else (((k - 2 : ℕ) : ℚ) + 1) ^ 2 * u (k - 2)) := by
  unfold opQ
  rw [map_add, map_sub, coeff_X_mul_gen, coeff_X_sq_mul_gen]
  cases k with
  | zero =>
    simp [coeff_eulerD]
  | succ k =>
    cases k with
    | zero =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, show 1 < 2 by omega, Nat.add_sub_cancel]
      simp only [map_add]
      simp only [map_nsmul]
      simp only [coeff_eulerD, PowerSeries.coeff_mk, nsmul_eq_mul]
      push_cast; ring
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ k + 2 < 2 by omega, Nat.add_sub_cancel]
      simp only [map_add]
      simp only [map_nsmul]
      simp only [coeff_eulerD, coeff_eulerD1, PowerSeries.coeff_mk, nsmul_eq_mul]
      push_cast; ring

lemma apery_diff_eqs :
    opP gfA = 0 ∧ opQ egfA = 0 ∧ opP gfB = 6 • PowerSeries.X ∧ opQ egfB = 6 • PowerSeries.X := by
  obtain ⟨hA0, hA1, hB0, hB1⟩ := apery_inits
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k
    rw [gfA, coeff_opP, map_zero]
    match k with
    | 0 => simp
    | 1 => simp [hA0, hA1]
    | m + 2 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ m + 2 < 2 by omega, Nat.add_sub_cancel]
      have h := aperyA_rec (m + 1) (by omega)
      unfold aperyRecAt at h
      simp only [Nat.add_sub_cancel] at h
      push_cast at h ⊢; linarith
  · ext k
    rw [egfA, coeff_opQ, map_zero]
    match k with
    | 0 => simp
    | 1 => simp [hA0, hA1]
    | m + 2 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ m + 2 < 2 by omega, Nat.add_sub_cancel]
      have h := aperyA_rec (m + 1) (by omega)
      unfold aperyRecAt at h
      simp only [Nat.add_sub_cancel] at h
      have hf1 : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hf0 : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfn : (m.factorial : ℚ) ≠ 0 := by positivity
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
      rw [show m + 2 - 1 = m + 1 by omega, hf1, hf0]
      push_cast at h ⊢
      field_simp [hfn, hm1, hm2]
      linear_combination h
  · ext k
    rw [gfB, coeff_opP, map_nsmul, PowerSeries.coeff_X, nsmul_eq_mul]
    match k with
    | 0 => simp
    | 1 => simp [hB0, hB1]
    | m + 2 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ m + 2 < 2 by omega, Nat.add_sub_cancel,
        show m + 2 ≠ 1 by omega, mul_zero]
      have h := aperyB_rec (m + 1) (by omega)
      unfold aperyRecAt at h
      simp only [Nat.add_sub_cancel] at h
      push_cast at h ⊢; linarith
  · ext k
    rw [egfB, coeff_opQ, map_nsmul, PowerSeries.coeff_X, nsmul_eq_mul]
    match k with
    | 0 => simp
    | 1 => simp [hB0, hB1]
    | m + 2 =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ m + 2 < 2 by omega, Nat.add_sub_cancel,
        show m + 2 ≠ 1 by omega, mul_zero]
      have h := aperyB_rec (m + 1) (by omega)
      unfold aperyRecAt at h
      simp only [Nat.add_sub_cancel] at h
      have hf1 : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hf0 : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfn : (m.factorial : ℚ) ≠ 0 := by positivity
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
      rw [show m + 2 - 1 = m + 1 by omega, hf1, hf0]
      push_cast at h ⊢
      field_simp [hfn, hm1, hm2]
      linear_combination h

/-! ### Part 7: Lemma `irr` (irrationality criterion) -/

lemma irrational_of_good_approx (r : ℝ) (hr : 0 < r)
    (h : ∃ ε : ℝ, 0 < ε ∧
      {pq : ℕ × ℕ | 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧
        0 < |r - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
        |r - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ (1 + ε)}.Infinite) :
    Irrational r := by
  obtain ⟨ε, hε, hinf⟩ := h
  intro ⟨q0, hq0⟩
  have hpos_q0 : 0 < q0 := by exact_mod_cast (hq0 ▸ hr)
  have hnum_pos : 0 < q0.num := Rat.num_pos.mpr hpos_q0
  set a : ℤ := q0.num
  set b : ℕ := q0.den
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast q0.pos
  have hr_eq : r = (a : ℝ) / (b : ℝ) := by
    rw [← hq0, Rat.cast_def]
  set Q : ℕ := Nat.ceil ((b : ℝ) ^ (1 / ε))
  set P : ℕ := Nat.ceil (r * (Q : ℝ) + 1)
  have hsub :
      {pq : ℕ × ℕ | 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧
        0 < |r - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
        |r - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ (1 + ε)} ⊆
      ((Finset.Icc 1 P ×ˢ Finset.Icc 1 Q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨p, q⟩ ⟨hp, hq, _, hpos_abs, hlt⟩
    have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hnum_ne : a * (q : ℤ) - (b : ℤ) * (p : ℤ) ≠ 0 := by
      intro heq
      have : r - (p : ℝ) / (q : ℝ) = 0 := by
        rw [hr_eq]; field_simp [hb_pos.ne', hqr.ne']
        have : (a : ℝ) * (q : ℝ) - (b : ℝ) * (p : ℝ) = 0 := by exact_mod_cast heq
        linarith
      rw [this, abs_zero] at hpos_abs
      exact lt_irrefl 0 hpos_abs
    have hge1 : (1 : ℝ) ≤ |(a : ℝ) * (q : ℝ) - (b : ℝ) * (p : ℝ)| := by
      have : (1 : ℤ) ≤ |a * (q : ℤ) - (b : ℤ) * (p : ℤ)| := Int.one_le_abs hnum_ne
      exact_mod_cast this
    have hlow : 1 / ((b : ℝ) * (q : ℝ)) ≤ |r - (p : ℝ) / (q : ℝ)| := by
      rw [hr_eq]
      have hrew : (a : ℝ) / (b : ℝ) - (p : ℝ) / (q : ℝ) =
          ((a : ℝ) * (q : ℝ) - (b : ℝ) * (p : ℝ)) / ((b : ℝ) * (q : ℝ)) := by
        field_simp [hb_pos.ne', hqr.ne']
      rw [hrew, abs_div, abs_of_pos (mul_pos hb_pos hqr)]
      exact div_le_div_of_nonneg_right hge1 (mul_pos hb_pos hqr).le
    have hcmp : 1 / ((b : ℝ) * (q : ℝ)) < 1 / (q : ℝ) ^ (1 + ε) := lt_of_le_of_lt hlow hlt
    have hqpow_pos : 0 < (q : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hqr _
    have hqeps : (q : ℝ) ^ ε < (b : ℝ) := by
      have hmul : (q : ℝ) ^ (1 + ε) < (b : ℝ) * (q : ℝ) := by
        have := (div_lt_div_iff₀ (mul_pos hb_pos hqr) hqpow_pos).mp hcmp
        linarith
      rw [Real.rpow_add hqr, Real.rpow_one] at hmul
      nlinarith
    have hq_le_r : (q : ℝ) ≤ (b : ℝ) ^ (1 / ε) := by
      have h1 : ((q : ℝ) ^ ε) ^ (1 / ε) ≤ (b : ℝ) ^ (1 / ε) :=
        Real.rpow_le_rpow (Real.rpow_pos_of_pos hqr _).le hqeps.le (by positivity)
      rw [← Real.rpow_mul hqr.le, mul_one_div_cancel hε.ne', Real.rpow_one] at h1
      exact h1
    have hqQ : q ≤ Q := by
      have : (q : ℝ) ≤ (Q : ℝ) := hq_le_r.trans (Nat.le_ceil _)
      exact_mod_cast this
    have hp_lt : (p : ℝ) ≤ r * (Q : ℝ) + 1 := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 + ε) :=
        Real.one_le_rpow (by exact_mod_cast hq) (by linarith)
      have hlt1 : |r - (p : ℝ) / (q : ℝ)| < 1 :=
        lt_of_lt_of_le hlt (by exact (div_le_one hqpow_pos).mpr hq1)
      have hpq : (p : ℝ) / (q : ℝ) < r + 1 := by
        have := (abs_lt.mp hlt1).1; linarith
      have hp_bound : (p : ℝ) < (r + 1) * (q : ℝ) := by
        rwa [div_lt_iff₀ hqr] at hpq
      have h1 : (p : ℝ) < r * (q : ℝ) + (q : ℝ) := by linarith
      -- Actually use |r * q - p| < 1 directly since q^ε ≥ 1!
      have hlt_q : |r * (q : ℝ) - (p : ℝ)| < 1 / (q : ℝ) ^ ε := by
        have hrew : |r * (q : ℝ) - (p : ℝ)| = |r - (p : ℝ) / (q : ℝ)| * (q : ℝ) := by
          have hqabs : |(q : ℝ)| = (q : ℝ) := abs_of_pos hqr
          calc |r * (q : ℝ) - (p : ℝ)|
              = |(r - (p : ℝ) / (q : ℝ)) * (q : ℝ)| := by congr 1; field_simp [hqr.ne']
            _ = |r - (p : ℝ) / (q : ℝ)| * |(q : ℝ)| := abs_mul _ _
            _ = |r - (p : ℝ) / (q : ℝ)| * (q : ℝ) := by rw [hqabs]
        rw [hrew]
        have hmul := mul_lt_mul_of_pos_right hlt hqr
        calc |r - (p : ℝ) / (q : ℝ)| * (q : ℝ)
            < 1 / (q : ℝ) ^ (1 + ε) * (q : ℝ) := hmul
          _ = 1 / (q : ℝ) ^ ε := by
              rw [Real.rpow_add hqr, Real.rpow_one]
              have hpe : (q : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hqr _).ne'
              field_simp [hqr.ne', hpe]
      have hqeps1 : 1 ≤ (q : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hq) hε.le
      have hlt_q1 : |r * (q : ℝ) - (p : ℝ)| < 1 :=
        lt_of_lt_of_le hlt_q ((div_le_one (Real.rpow_pos_of_pos hqr _)).mpr hqeps1)
      have hrq : r * (q : ℝ) ≤ r * (Q : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hqQ) hr.le
      have := (abs_lt.mp hlt_q1).1
      linarith
    have hpP : p ≤ P := by
      have : (p : ℝ) ≤ (P : ℝ) := hp_lt.trans (Nat.le_ceil _)
      exact_mod_cast this
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hp, hpP⟩, ⟨hq, hqQ⟩⟩
  exact hinf (Set.Finite.subset (Finset.finite_toSet _) hsub)

end OMA.P_2501

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00716_c2.main := by
  refine ⟨?_, OMA.P_2501.hxi_eval_zero_one, OMA.P_2501.hxi_coeff_recurrence,
    OMA.P_2501.hxi_an_closed, OMA.P_2501.apery_inits,
    fun n hn => ⟨OMA.P_2501.aperyA_rec n hn, OMA.P_2501.aperyB_rec n hn⟩,
    OMA.P_2501.apery_casoratian, OMA.P_2501.apery_ratio_sum,
    OMA.P_2501.apery_ratio_strictMono, OMA.P_2501.apery_sol_basis,
    OMA.P_2501.apery_sol_unique, OMA.P_2501.aperyB_denom,
    OMA.P_2501.apery_diff_eqs, OMA.P_2501.irrational_of_good_approx⟩
  intro n hn
  exact ⟨OMA.P_2501.hxi_natDegree n hn, OMA.P_2501.hxi_coeff_lead n hn,
    OMA.P_2501.hxi_coeff_sublead n hn, OMA.P_2501.hxi_coeff_min n hn,
    OMA.P_2501.hxi_coeff_low_zero n hn, OMA.P_2501.hxi_coeff_an_rec n⟩
