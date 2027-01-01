import OMAStatements.S_mo_302130_c2
import Mathlib

open scoped BigOperators
open Polynomial Matrix Finset

namespace OMA.P_mo_302130_c2

/-! The route (binomial factorisation into two power matrices, Vandermonde factors, the factors
n of the columns 1 and n - 1) is the one in Darij Grinberg's comments on the question page. -/

/-- The polynomial x (x - 1) ... (x - (n - 1)). -/
noncomputable def P : ℕ → ℤ[X]
  | 0 => 1
  | (m + 1) => P m * (X - C (m : ℤ))

lemma P_succ (m : ℕ) : P (m + 1) = P m * (X - C (m : ℤ)) := rfl

lemma evalP (n : ℕ) (t : ℤ) : ∏ j : Fin n, (t - ((j : ℕ) : ℤ)) = (P n).eval t := by
  induction n with
  | zero => simp [P]
  | succ n ih => rw [Fin.prod_univ_castSucc, P_succ]; simp [ih]

lemma coeff_hi : ∀ n k : ℕ, n < k → (P n).coeff k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; simp [P, Polynomial.coeff_one]; omega
  | succ n ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [P_succ, coeff_mul_X_sub_C, ih k (by omega), ih (k + 1) (by omega)]
    simp

lemma coeff_top : ∀ n : ℕ, (P n).coeff n = 1 := by
  intro n
  induction n with
  | zero => simp [P]
  | succ n ih => rw [P_succ, coeff_mul_X_sub_C, ih, coeff_hi n (n + 1) (by omega)]; simp

lemma coeff_zero' : ∀ m : ℕ, (P (m + 1)).coeff 0 = 0 := by
  intro m
  induction m with
  | zero => simp [P]
  | succ m ih => rw [P_succ, Polynomial.mul_coeff_zero, ih]; simp

lemma coeff_one' : ∀ m : ℕ, (P (m + 1)).coeff 1 = (-1) ^ m * (m.factorial : ℤ) := by
  intro m
  induction m with
  | zero => rw [P_succ, coeff_mul_X_sub_C]; simp [P]
  | succ m ih =>
    rw [P_succ, coeff_mul_X_sub_C, coeff_zero', ih, Nat.factorial_succ]
    push_cast
    ring

lemma coeff_sub : ∀ m : ℕ, 2 * (P (m + 1)).coeff m = -(((m : ℤ) + 1) * m) := by
  intro m
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [P_succ, coeff_mul_X_sub_C, coeff_top]
    push_cast
    linarith

lemma coeff_sign : ∀ n k : ℕ, 0 ≤ (-1 : ℤ) ^ (n + k) * (P n).coeff k := by
  intro n
  induction n with
  | zero =>
    intro k
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp [P]
    · simp [P, Polynomial.coeff_one]; omega
  | succ n ih =>
    intro k
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      rw [P_succ, Polynomial.mul_coeff_zero]
      have h0 := ih 0
      have e : (-1 : ℤ) ^ (n + 1 + 0) * ((P n).coeff 0 * (X - C (n : ℤ)).coeff 0)
          = (n : ℤ) * ((-1 : ℤ) ^ (n + 0) * (P n).coeff 0) := by
        simp [pow_succ]; ring
      rw [e]
      positivity
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [P_succ, coeff_mul_X_sub_C]
      have h1 := ih k
      have h2 := ih (k + 1)
      have e : (-1 : ℤ) ^ (n + 1 + (k + 1)) * ((P n).coeff k - (P n).coeff (k + 1) * (n : ℤ))
          = (-1 : ℤ) ^ (n + k) * (P n).coeff k
            + (n : ℤ) * ((-1 : ℤ) ^ (n + (k + 1)) * (P n).coeff (k + 1)) := by
        ring
      rw [e]
      positivity

/-! ### The matrices -/

/-- The nodes 0, ..., n - 1 with one more node t in front. -/
def xs (n : ℕ) (t : ℤ) : Fin (n + 1) → ℤ := Fin.cons t (fun i : Fin n => ((i : ℕ) : ℤ))

/-- Descending powers. -/
def Wm (n : ℕ) (s : ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i k => (xs n s i) ^ (n - (k : ℕ))

lemma Wm_eq (n : ℕ) (s : ℤ) : Wm n s = projVandermonde 1 (xs n s) := by
  ext i k
  simp only [Wm, Matrix.of_apply, projVandermonde_apply, Pi.one_apply, one_pow, one_mul,
    Fin.val_rev]
  congr 1
  omega

def V0 (n : ℕ) : ℤ := ∏ i : Fin n, ∏ j ∈ Ioi i, (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))

def V0' (n : ℕ) : ℤ := ∏ i : Fin n, ∏ j ∈ Ioi i, (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))

lemma detV (n : ℕ) (t : ℤ) :
    (vandermonde (xs n t)).det = (-1) ^ n * (P n).eval t * V0 n := by
  rw [det_vandermonde, Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map, ← evalP]
  have h1 : ∏ x : Fin n, (xs n t ((Fin.succEmb n) x) - xs n t 0)
      = (-1) ^ n * ∏ j : Fin n, (t - ((j : ℕ) : ℤ)) := by
    have : ∀ x : Fin n, xs n t ((Fin.succEmb n) x) - xs n t 0 = (-1) * (t - ((x : ℕ) : ℤ)) := by
      intro x; simp [xs]
    simp_rw [this]
    rw [Finset.prod_mul_distrib]
    simp
  have h2 : ∏ i : Fin n, ∏ j ∈ Ioi i.succ, (xs n t j - xs n t i.succ) = V0 n := by
    unfold V0
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Fin.Ioi_succ, Finset.prod_map]
    simp [xs]
  rw [h1, h2]

lemma detW (n : ℕ) (s : ℤ) : (Wm n s).det = (P n).eval s * V0' n := by
  rw [Wm_eq, det_projVandermonde, Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map,
    ← evalP]
  have h1 : ∏ x : Fin n, ((1 : Fin (n + 1) → ℤ) ((Fin.succEmb n) x) * xs n s 0
      - (1 : Fin (n + 1) → ℤ) 0 * xs n s ((Fin.succEmb n) x))
      = ∏ j : Fin n, (s - ((j : ℕ) : ℤ)) := by
    refine Finset.prod_congr rfl (fun x _ => ?_)
    simp [xs]
  have h2 : ∏ i : Fin n, ∏ j ∈ Ioi i.succ, ((1 : Fin (n + 1) → ℤ) j * xs n s i.succ
      - (1 : Fin (n + 1) → ℤ) i.succ * xs n s j) = V0' n := by
    unfold V0'
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Fin.Ioi_succ, Finset.prod_map]
    simp [xs]
  rw [h1, h2]

/-- Signed minors of the n × (n+1) ascending power matrix. -/
def mV (n : ℕ) (k : Fin (n + 1)) : ℤ :=
  (-1) ^ (k : ℕ) * ((vandermonde (xs n 0)).submatrix Fin.succ k.succAbove).det

/-- Signed minors of the n × (n+1) descending power matrix. -/
def mW (n : ℕ) (k : Fin (n + 1)) : ℤ :=
  (-1) ^ (k : ℕ) * ((Wm n 0).submatrix Fin.succ k.succAbove).det

lemma subV (n : ℕ) (t : ℤ) (k : Fin (n + 1)) :
    (vandermonde (xs n t)).submatrix Fin.succ k.succAbove
      = (vandermonde (xs n 0)).submatrix Fin.succ k.succAbove := by
  ext i j; simp [vandermonde, xs]

lemma subW (n : ℕ) (s : ℤ) (k : Fin (n + 1)) :
    (Wm n s).submatrix Fin.succ k.succAbove = (Wm n 0).submatrix Fin.succ k.succAbove := by
  ext i j; simp [Wm, xs]

lemma laplaceV (n : ℕ) (t : ℤ) :
    (vandermonde (xs n t)).det = ∑ k : Fin (n + 1), t ^ (k : ℕ) * mV n k := by
  rw [det_succ_row_zero]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [subV]
  simp [mV, vandermonde, xs]
  ring

lemma laplaceW (n : ℕ) (s : ℤ) :
    (Wm n s).det = ∑ k : Fin (n + 1), s ^ (n - (k : ℕ)) * mW n k := by
  rw [det_succ_row_zero]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [subW]
  simp [mW, Wm, xs]
  ring

lemma mV_eq (n : ℕ) (k : Fin (n + 1)) :
    mV n k = (-1) ^ n * V0 n * (P n).coeff (k : ℕ) := by
  have hpoly : (∑ j : Fin (n + 1), C (mV n j) * X ^ (j : ℕ)) = C ((-1) ^ n * V0 n) * P n := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_finset_sum]
    have := laplaceV n t
    rw [detV] at this
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [show ∑ j : Fin (n + 1), mV n j * t ^ (j : ℕ) = ∑ j : Fin (n + 1), t ^ (j : ℕ) * mV n j from
      Finset.sum_congr rfl (fun j _ => mul_comm _ _), ← this]
    ring
  have hc := congrArg (fun p => p.coeff (k : ℕ)) hpoly
  simp only [Polynomial.finset_sum_coeff, coeff_C_mul, coeff_X_pow] at hc
  rw [Finset.sum_eq_single k] at hc
  · simpa using hc
  · intro j _ hj
    have : (k : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma mW_eq (n : ℕ) (k : Fin (n + 1)) :
    mW n k = V0' n * (P n).coeff (n - (k : ℕ)) := by
  have hpoly : (∑ j : Fin (n + 1), C (mW n j) * X ^ (n - (j : ℕ))) = C (V0' n) * P n := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_finset_sum]
    have := laplaceW n s
    rw [detW] at this
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [show ∑ j : Fin (n + 1), mW n j * s ^ (n - (j : ℕ))
        = ∑ j : Fin (n + 1), s ^ (n - (j : ℕ)) * mW n j from
      Finset.sum_congr rfl (fun j _ => mul_comm _ _), ← this]
    ring
  have hc := congrArg (fun p => p.coeff (n - (k : ℕ))) hpoly
  simp only [Polynomial.finset_sum_coeff, coeff_C_mul, coeff_X_pow] at hc
  rw [Finset.sum_eq_single k] at hc
  · simpa using hc
  · intro j _ hj
    have : n - (k : ℕ) ≠ n - (j : ℕ) := by
      intro h
      apply hj
      apply Fin.ext
      have := k.2
      have := j.2
      omega
    simp [this]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- The (n+1) × (n+1) matrix of n-th powers of sums of nodes. -/
def Mt (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => (xs n 0 i + xs n 0 j) ^ n

lemma Mt_eq (n : ℕ) :
    Mt n = vandermonde (xs n 0) * diagonal (fun k : Fin (n + 1) => ((n.choose (k : ℕ) : ℕ) : ℤ))
      * (Wm n 0)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Mt, Matrix.of_apply, vandermonde, Wm]
  rw [add_pow, ← Fin.sum_univ_eq_sum_range
    (fun m => xs n 0 i ^ m * xs n 0 j ^ (n - m) * ((n.choose m : ℕ) : ℤ)) (n + 1)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- The determinant as a sum over the left-out power. -/
lemma det_formula (n : ℕ) :
    (Matrix.of fun i j : Fin n => (((i : ℕ) : ℤ) + ((j : ℕ) : ℤ)) ^ n).det
      = ∑ k : Fin (n + 1), mW n k *
          ((∏ j ∈ Finset.univ.erase k, ((n.choose (j : ℕ) : ℕ) : ℤ)) * mV n k) := by
  have h1 : (Matrix.of fun i j : Fin n => (((i : ℕ) : ℤ) + ((j : ℕ) : ℤ)) ^ n).det
      = adjugate (Mt n) 0 0 := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.succAbove_zero, Fin.val_zero, add_zero, pow_zero, one_mul]
    congr 1
  rw [h1, Mt_eq, adjugate_mul_distrib, adjugate_mul_distrib, adjugate_diagonal, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.diagonal_mul, ← adjugate_transpose, Matrix.transpose_apply,
    adjugate_fin_succ_eq_det_submatrix, adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.succAbove_zero, Fin.val_zero, zero_add, mV, mW]

lemma card_pairs (n : ℕ) : ∑ i : Fin n, (Ioi i).card = n * (n - 1) / 2 := by
  have h : ∀ i : Fin n, (Ioi i).card = n - 1 - (i : ℕ) := fun i => Fin.card_Ioi i
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, Finset.sum_range_reflect (fun i => i) n,
    Finset.sum_range_id]

lemma V0'_eq (n : ℕ) : V0' n = (-1) ^ (n * (n - 1) / 2) * V0 n := by
  unfold V0' V0
  have : ∀ i : Fin n, ∏ j ∈ Ioi i, (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))
      = (-1) ^ (Ioi i).card * ∏ j ∈ Ioi i, (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) := by
    intro i
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    ring
  simp_rw [this]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, card_pairs]

lemma V0_eq (m : ℕ) : V0 (m + 1) = (Nat.superFactorial m : ℤ) := by
  have := Matrix.det_vandermonde_id_eq_superFactorial (R := ℤ) m
  rw [det_vandermonde] at this
  exact this

/-- The sum that remains after the two Vandermonde factors are taken out. -/
noncomputable def tau (n : ℕ) (k : Fin (n + 1)) : ℤ :=
  (-1) ^ n * ((P n).coeff (n - (k : ℕ)) *
    ((∏ j ∈ Finset.univ.erase k, ((n.choose (j : ℕ) : ℕ) : ℤ)) * (P n).coeff (k : ℕ)))

lemma signed_det (n : ℕ) :
    (-1) ^ (n * (n - 1) / 2) * (Matrix.of fun i j : Fin n => (((i : ℕ) : ℤ) + ((j : ℕ) : ℤ)) ^ n).det
      = V0 n ^ 2 * ∑ k : Fin (n + 1), tau n k := by
  rw [det_formula, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mV_eq, mW_eq, V0'_eq, tau]
  have h1 : ((-1 : ℤ) ^ (n * (n - 1) / 2)) * ((-1 : ℤ) ^ (n * (n - 1) / 2)) = 1 := by
    rw [← mul_pow]; simp
  have h2 : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by
    rw [← mul_pow]; simp
  linear_combination (V0 n ^ 2 * (P n).coeff (n - (k : ℕ)) *
    (∏ j ∈ Finset.univ.erase k, ((n.choose (j : ℕ) : ℕ) : ℤ)) * (P n).coeff (k : ℕ) * (-1) ^ n) * h1

lemma tau_nonneg (n : ℕ) (k : Fin (n + 1)) : 0 ≤ tau n k := by
  have hk := k.2
  have h1 := coeff_sign n (n - (k : ℕ))
  have h2 := coeff_sign n (k : ℕ)
  have h3 : (0 : ℤ) ≤ ∏ j ∈ Finset.univ.erase k, ((n.choose (j : ℕ) : ℕ) : ℤ) :=
    Finset.prod_nonneg (fun j _ => by positivity)
  have e : (-1 : ℤ) ^ n = (-1) ^ (n + (n - (k : ℕ))) * (-1) ^ (n + (k : ℕ)) := by
    rw [← pow_add]
    have : n + (n - (k : ℕ)) + (n + (k : ℕ)) = n + 2 * n := by omega
    rw [this, pow_add, pow_mul]
    simp
  have e2 : tau n k = ((-1 : ℤ) ^ (n + (n - (k : ℕ))) * (P n).coeff (n - (k : ℕ)))
      * ((∏ j ∈ Finset.univ.erase k, ((n.choose (j : ℕ) : ℕ) : ℤ))
        * ((-1 : ℤ) ^ (n + (k : ℕ)) * (P n).coeff (k : ℕ))) := by
    rw [tau, e]; ring
  rw [e2]
  positivity

lemma prod_two_dvd {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) (a b : ι)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : f a * f b ∣ ∏ j ∈ s, f j := by
  rw [← Finset.mul_prod_erase s f ha]
  exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem f (Finset.mem_erase.2 ⟨hab.symm, hb⟩))

lemma key_dvd (m : ℕ) :
    ((m : ℤ) + 3) ∣ (P (m + 3)).coeff (m + 2) * (P (m + 3)).coeff 1 := by
  have h1 := coeff_sub (m + 2)
  have h2 := coeff_one' (m + 2)
  have h3 : (2 : ℤ) ∣ ((m + 2).factorial : ℤ) := by
    have : (2 : ℕ) ∣ (m + 2).factorial := Nat.dvd_factorial (by norm_num) (by omega)
    exact_mod_cast this
  obtain ⟨w, hw⟩ := h3
  refine ⟨-(((m : ℤ) + 2) * ((-1) ^ (m + 2) * w)), ?_⟩
  rw [h2, hw]
  push_cast at h1
  linear_combination ((-1) ^ (m + 2) * w) * h1

lemma tau_dvd (m : ℕ) (k : Fin (m + 3 + 1)) : (((m + 3 : ℕ) : ℤ)) ^ 2 ∣ tau (m + 3) k := by
  have hk := k.2
  have hn1 : ((m + 3 : ℕ) : ℤ) = ((m + 3).choose 1 : ℕ) := by simp
  have hn2 : ((m + 3 : ℕ) : ℤ) = ((m + 3).choose (m + 2) : ℕ) := by
    rw [show m + 2 = (m + 3) - 1 by omega, Nat.choose_symm (by omega)]; simp
  let i1 : Fin (m + 3 + 1) := ⟨1, by omega⟩
  let i2 : Fin (m + 3 + 1) := ⟨m + 2, by omega⟩
  have h12 : i1 ≠ i2 := by
    intro h; have := congrArg Fin.val h; simp [i1, i2] at this
  unfold tau
  by_cases h0 : (k : ℕ) = 0
  · rw [h0, coeff_zero' (m + 2)]; simp
  by_cases hn : (k : ℕ) = m + 3
  · rw [hn, Nat.sub_self, coeff_zero' (m + 2)]; simp
  by_cases hk1 : (k : ℕ) = 1
  · -- factor n from the product at index m + 2, and n from the two coefficients
    have hne : i2 ≠ k := by
      intro h; have := congrArg Fin.val h; simp [i2] at this; omega
    have hd : ((m + 3 : ℕ) : ℤ) ∣ ∏ j ∈ Finset.univ.erase k, (((m + 3).choose (j : ℕ) : ℕ) : ℤ) := by
      rw [hn2]
      exact Finset.dvd_prod_of_mem (fun j : Fin (m + 3 + 1) => (((m + 3).choose (j : ℕ) : ℕ) : ℤ))
        (Finset.mem_erase.2 ⟨hne, Finset.mem_univ i2⟩)
    have hc := key_dvd m
    rw [hk1, show m + 3 - 1 = m + 2 by omega]
    obtain ⟨u, hu⟩ := hd
    obtain ⟨v, hv⟩ := hc
    refine ⟨(-1) ^ (m + 3) * (u * v), ?_⟩
    push_cast at hu hv ⊢
    rw [hu]
    linear_combination ((-1) ^ (m + 3) * (((m : ℤ) + 3) * u)) * hv
  by_cases hk2 : (k : ℕ) = m + 2
  · have hne : i1 ≠ k := by
      intro h; have := congrArg Fin.val h; simp [i1] at this; omega
    have hd : ((m + 3 : ℕ) : ℤ) ∣ ∏ j ∈ Finset.univ.erase k, (((m + 3).choose (j : ℕ) : ℕ) : ℤ) := by
      rw [hn1]
      exact Finset.dvd_prod_of_mem (fun j : Fin (m + 3 + 1) => (((m + 3).choose (j : ℕ) : ℕ) : ℤ))
        (Finset.mem_erase.2 ⟨hne, Finset.mem_univ i1⟩)
    have hc := key_dvd m
    rw [hk2, show m + 3 - (m + 2) = 1 by omega]
    obtain ⟨u, hu⟩ := hd
    obtain ⟨v, hv⟩ := hc
    refine ⟨(-1) ^ (m + 3) * (u * v), ?_⟩
    push_cast at hu hv ⊢
    rw [hu]
    linear_combination ((-1) ^ (m + 3) * (((m : ℤ) + 3) * u)) * hv
  · have hne1 : i1 ≠ k := by
      intro h; have := congrArg Fin.val h; simp [i1] at this; omega
    have hne2 : i2 ≠ k := by
      intro h; have := congrArg Fin.val h; simp [i2] at this; omega
    have hd : ((m + 3 : ℕ) : ℤ) ^ 2
        ∣ ∏ j ∈ Finset.univ.erase k, (((m + 3).choose (j : ℕ) : ℕ) : ℤ) := by
      have := prod_two_dvd (Finset.univ.erase k)
        (fun j : Fin (m + 3 + 1) => (((m + 3).choose (j : ℕ) : ℕ) : ℤ)) i1 i2
        (Finset.mem_erase.2 ⟨hne1, Finset.mem_univ i1⟩)
        (Finset.mem_erase.2 ⟨hne2, Finset.mem_univ i2⟩) h12
      have e : ((m + 3 : ℕ) : ℤ) ^ 2
          = (((m + 3).choose 1 : ℕ) : ℤ) * (((m + 3).choose (m + 2) : ℕ) : ℤ) := by
        rw [pow_two, ← hn1, ← hn2]
      rw [e]
      exact this
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right hd _) _) _

lemma tau_one_pos (m : ℕ) : 0 < tau (m + 3) (⟨1, by omega⟩ : Fin (m + 3 + 1)) := by
  refine lt_of_le_of_ne (tau_nonneg _ _) (Ne.symm ?_)
  unfold tau
  have h1 := coeff_sub (m + 2)
  have h2 := coeff_one' (m + 2)
  have hA : (P (m + 3)).coeff (m + 2) ≠ 0 := by
    intro h
    rw [h] at h1
    push_cast at h1
    nlinarith
  have hB : (P (m + 3)).coeff 1 ≠ 0 := by
    rw [h2]
    have : ((m + 2).factorial : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) this
  have hC : (∏ j ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin (m + 3 + 1)),
      (((m + 3).choose (j : ℕ) : ℕ) : ℤ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 (fun j _ => ?_)
    have hj := j.2
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  simp only [show m + 3 - 1 = m + 2 by omega]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero hA (mul_ne_zero hC hB))

lemma prod_Icc_fact (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, (k.factorial : ℤ) = (Nat.superFactorial n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.superFactorial_succ]
    push_cast
    ring

lemma sf_pos (m : ℕ) : 0 < Nat.superFactorial m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.superFactorial_succ]; exact Nat.mul_pos (Nat.factorial_pos _) ih

theorem strong (n : ℕ) (hn : 3 ≤ n) :
    ∃ b : ℤ, 0 < b ∧
      (-1) ^ (n * (n - 1) / 2)
          * (Matrix.of fun i j : Fin n => (((i : ℕ) : ℤ) + ((j : ℕ) : ℤ)) ^ n).det
        = b * (((n - 2).factorial : ℤ) * (n : ℤ) * ∏ k ∈ Finset.Icc 1 n, (k.factorial : ℤ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hdvd : (((m + 3 : ℕ) : ℤ)) ^ 2 ∣ ∑ k : Fin (m + 3 + 1), tau (m + 3) k :=
    Finset.dvd_sum (fun k _ => tau_dvd m k)
  have hpos : 0 < ∑ k : Fin (m + 3 + 1), tau (m + 3) k := by
    refine lt_of_lt_of_le (tau_one_pos m) ?_
    exact Finset.single_le_sum (fun k _ => tau_nonneg (m + 3) k) (Finset.mem_univ _)
  obtain ⟨T, hT⟩ := hdvd
  have hTpos : 0 < T := by
    rw [hT] at hpos
    have h3 : (0 : ℤ) < (((m + 3 : ℕ) : ℤ)) ^ 2 := by positivity
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h3.le hneg]
  refine ⟨(Nat.superFactorial m : ℤ) * T, ?_, ?_⟩
  · have : (0 : ℤ) < (Nat.superFactorial m : ℤ) := by
      exact_mod_cast sf_pos m
    positivity
  · rw [signed_det, hT, prod_Icc_fact, V0_eq (m + 2), show m + 3 - 2 = m + 1 by omega]
    rw [show m + 3 = (m + 2) + 1 by omega, Nat.superFactorial_succ (m + 2),
      Nat.superFactorial_succ (m + 1), Nat.superFactorial_succ m]
    simp only [Nat.factorial_succ]
    push_cast
    ring

theorem final :
    (∀ n : ℕ, 3 ≤ n → (n : ℤ) ^ 2 ∣ OMA.S_mo_302130_c2.a n) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ b : ℤ, 0 < b ∧
      (-1) ^ (n * (n - 1) / 2) * OMA.S_mo_302130_c2.a n
        = b * (((n - 2).factorial : ℤ) * (n : ℤ) * ∏ k ∈ Finset.Icc 1 n, (k.factorial : ℤ))) := by
  have ha : ∀ n : ℕ, OMA.S_mo_302130_c2.a n
      = (Matrix.of fun i j : Fin n => (((i : ℕ) : ℤ) + ((j : ℕ) : ℤ)) ^ n).det := fun n => rfl
  simp only [ha]
  refine ⟨fun n hn => ?_, strong⟩
  obtain ⟨b, _, hb⟩ := strong n hn
  have hu : IsUnit ((-1 : ℤ) ^ (n * (n - 1) / 2)) := (isUnit_one.neg).pow _
  rw [← hu.dvd_mul_left, hb]
  have h1 : (n : ℤ) ∣ ∏ k ∈ Finset.Icc 1 n, (k.factorial : ℤ) := by
    have h2 : (n : ℤ) ∣ (n.factorial : ℤ) := by
      exact_mod_cast Nat.dvd_factorial (by omega) le_rfl
    exact h2.trans (Finset.dvd_prod_of_mem (fun k : ℕ => (k.factorial : ℤ))
      (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩))
  obtain ⟨w, hw⟩ := h1
  refine ⟨b * ((n - 2).factorial : ℤ) * w, ?_⟩
  rw [hw]
  ring

end OMA.P_mo_302130_c2

theorem OMA.solution : type_of% @OMA.S_mo_302130_c2.main := OMA.P_mo_302130_c2.final
