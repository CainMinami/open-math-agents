import OMAStatements.S_arxiv_1811_00248_c2
import Mathlib

namespace HankelCat
open Finset Matrix OMA.S_arxiv_1811_00248_c2

/-- Ballot numbers: coordinates of `x^n` in the orthogonal polynomials of the shifted Catalan moments. -/
def b (n k : ℕ) : ℚ := ((2 * n + 1).choose (n + k + 1) : ℚ) - (2 * n + 1).choose (n + k + 2)

lemma b_zero_of_lt {n k : ℕ} (h : n < k) : b n k = 0 := by
  unfold b; rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma b_diag (n : ℕ) : b n n = 1 := by
  unfold b
  rw [show n + n + 1 = 2 * n + 1 by ring, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma b_succ_succ (n k : ℕ) : b (n + 1) (k + 1) = b n k + 2 * b n (k + 1) + b n (k + 2) := by
  unfold b
  have h1 : (2 * (n + 1) + 1).choose (n + 1 + (k + 1) + 1) =
      (2 * n + 1).choose (n + k + 1) + 2 * (2 * n + 1).choose (n + k + 2) +
        (2 * n + 1).choose (n + k + 3) := by
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring,
      show n + 1 + (k + 1) + 1 = (n + k + 1) + 1 + 1 by ring]
    simp only [Nat.choose_succ_succ']; ring_nf
  have h2 : (2 * (n + 1) + 1).choose (n + 1 + (k + 1) + 2) =
      (2 * n + 1).choose (n + k + 2) + 2 * (2 * n + 1).choose (n + k + 3) +
        (2 * n + 1).choose (n + k + 4) := by
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring,
      show n + 1 + (k + 1) + 2 = (n + k + 2) + 1 + 1 by ring]
    simp only [Nat.choose_succ_succ']; ring_nf
  rw [h1, h2, show n + (k + 1) + 1 = n + k + 2 by ring, show n + (k + 1) + 2 = n + k + 3 by ring,
    show n + (k + 2) + 1 = n + k + 3 by ring, show n + (k + 2) + 2 = n + k + 4 by ring]
  push_cast; ring

lemma b_succ_zero (n : ℕ) : b (n + 1) 0 = 2 * b n 0 + b n 1 := by
  unfold b
  have h0 : (2 * n + 1).choose n = (2 * n + 1).choose (n + 1) :=
    Nat.choose_symm_of_eq_add (by ring)
  have h1 : (2 * (n + 1) + 1).choose (n + 1 + 0 + 1) =
      (2 * n + 1).choose (n + 1) + 2 * (2 * n + 1).choose (n + 1) +
        (2 * n + 1).choose (n + 2) := by
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring,
      show n + 1 + 0 + 1 = n + 1 + 1 by ring]
    rw [Nat.choose_succ_succ' (2 * n + 1 + 1), Nat.choose_succ_succ' (2 * n + 1),
      Nat.choose_succ_succ' (2 * n + 1), h0]; ring_nf
  have h2 : (2 * (n + 1) + 1).choose (n + 1 + 0 + 2) =
      (2 * n + 1).choose (n + 1) + 2 * (2 * n + 1).choose (n + 2) +
        (2 * n + 1).choose (n + 3) := by
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring,
      show n + 1 + 0 + 2 = (n + 1) + 1 + 1 by ring]
    simp only [Nat.choose_succ_succ']; ring_nf
  rw [h1, h2]; simp only [add_zero]
  push_cast; ring

/-- tridiagonal Toeplitz entries -/
def J (c : ℚ) (l k : ℕ) : ℚ := if l = k then c else if l + 1 = k ∨ k + 1 = l then 1 else 0

lemma b_row (n i k : ℕ) (hi : i < n) (hk : k < n) :
    b (i + 1) k = ∑ l ∈ range n, b i l * J 2 l k := by
  have key : ∀ l, b i l * J 2 l k = (if l = k then 2 * b i k else 0) +
      (if l = k + 1 then b i (k + 1) else 0) +
      (if l + 1 = k then b i l else 0) := by
    intro l; unfold J
    rcases lt_trichotomy l k with h | h | h
    · rw [if_neg h.ne, if_neg h.ne, if_neg (show ¬ l = k + 1 by omega)]
      by_cases h' : l + 1 = k
      · rw [if_pos (Or.inl h'), if_pos h']; ring
      · rw [if_neg (by omega), if_neg h']; ring
    · subst h; simp; ring
    · rw [if_neg (show ¬ l = k by omega), if_neg (show ¬ l = k by omega), if_neg (show ¬ l + 1 = k by omega)]
      by_cases h' : l = k + 1
      · subst h'; simp
      · rw [if_neg (by omega), if_neg h']; simp
  simp_rw [key, sum_add_distrib]
  rw [sum_ite_eq' , sum_ite_eq']
  rw [if_pos (mem_range.2 hk)]
  have e2 : (if k + 1 ∈ range n then b i (k + 1) else 0) = b i (k + 1) := by
    split_ifs with h
    · rfl
    · rw [b_zero_of_lt]; simp at h; omega
  rw [e2]
  cases k with
  | zero => simp [b_succ_zero]
  | succ k =>
    have : ∀ l, (if l + 1 = k + 1 then b i l else 0) = if l = k then b i k else 0 := by
      intro l; by_cases h : l = k <;> simp [h]
    simp_rw [this]
    rw [sum_ite_eq', if_pos (mem_range.2 (by omega)), b_succ_succ]; ring

lemma shift (i j : ℕ) (N : ℕ) (hi : i < N) (hj : j < N) :
    ∑ k ∈ range N, b (i + 1) k * b j k = ∑ k ∈ range N, b i k * b (j + 1) k := by
  have h1 : ∑ k ∈ range N, b (i + 1) k * b j k =
      ∑ k ∈ range N, ∑ l ∈ range N, b i l * J 2 l k * b j k :=
    sum_congr rfl fun k hk => by rw [b_row N i k hi (mem_range.1 hk), sum_mul]
  have h2 : ∑ k ∈ range N, b i k * b (j + 1) k =
      ∑ k ∈ range N, ∑ l ∈ range N, b i k * (b j l * J 2 l k) :=
    sum_congr rfl fun k hk => by rw [b_row N j k hj (mem_range.1 hk), mul_sum]
  rw [h1, h2, sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  have : J 2 k l = J 2 l k := by
    unfold J; simp only [eq_comm (a := k) (b := l), or_comm (a := k + 1 = l)]
  rw [this]; ring

lemma gram (i : ℕ) : ∀ (j N : ℕ), i < N → i + j < N + 1 → j < N →
    ∑ k ∈ range N, b i k * b j k = b (i + j) 0 := by
  induction i with
  | zero =>
    intro j N h _ hj
    rw [sum_eq_single 0]
    · simp [b_diag]
    · intro k _ hk; rw [b_zero_of_lt (Nat.pos_of_ne_zero hk)]; simp
    · intro h'; exact absurd (mem_range.2 h) h'
  | succ i ih =>
    intro j N h hh hj
    by_cases hj' : j + 1 < N
    · rw [shift i j N (by omega) hj, ih (j + 1) N (by omega) (by omega) hj']; congr 1; ring
    · have : i = 0 := by omega
      subst this
      rw [shift 0 j N (by omega) hj, sum_eq_single 0]
      · rw [b_diag, one_mul]; congr 1; ring
      · intro k _ hk; rw [b_zero_of_lt (Nat.pos_of_ne_zero hk)]; simp
      · intro h'; exact absurd (mem_range.2 (by omega)) h'

/-- the sum may be cut at any point past one of the two indices -/
lemma gram' (i j n : ℕ) (hi : i < n) : ∑ k ∈ range n, b i k * b j k = b (i + j) 0 := by
  rw [← gram i j (n + i + j) (by omega) (by omega) (by omega)]
  refine sum_subset (range_subset_range.2 (by omega)) fun k _ hk => ?_
  rw [b_zero_of_lt (k := k) (n := i)]; · simp
  simp at hk; omega

lemma coeff_two (n : ℕ) : coeff 2 n = b n 0 := by
  unfold coeff b
  have h1 : (2 * n + 1 + 1) * (2 * n + 1).choose n = (2 * n + 1 + 1).choose (n + 1) * (n + 1) :=
    Nat.add_one_mul_choose_eq _ _
  have h2 : (2 * n + 1).choose (n + 1 + 1) * (n + 1 + 1) = (2 * n + 1).choose (n + 1) * (2 * n + 1 - (n + 1)) :=
    Nat.choose_succ_right_eq _ _
  have h3 : (2 * n + 2).choose (n + 1) * (n + 1) = (2 * n + 2).choose n * (2 * n + 2 - n) :=
    Nat.choose_succ_right_eq _ _
  have h0 : (2 * n + 1).choose n = (2 * n + 1).choose (n + 1) :=
    Nat.choose_symm_of_eq_add (by ring)
  rw [show 2 * n + 1 - (n + 1) = n by omega] at h2
  rw [show 2 * n + 2 - n = n + 2 by omega] at h3
  rw [h0] at h1
  simp only [add_zero]
  rw [show n + 1 + 1 = n + 2 by ring] at h2
  rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring] at h1
  have q1 : ((2 * n + 2 : ℚ)) * (2 * n + 1).choose (n + 1) = (2 * n + 2).choose (n + 1) * (n + 1) := by
    exact_mod_cast h1
  have q2 : ((2 * n + 1).choose (n + 2) : ℚ) * (n + 2) = (2 * n + 1).choose (n + 1) * n := by
    exact_mod_cast h2
  have q3 : ((2 * n + 2).choose (n + 1) : ℚ) * (n + 1) = (2 * n + 2).choose n * (n + 2) := by
    exact_mod_cast h3
  have p1 : (2 * n + 2 : ℚ) ≠ 0 := by positivity
  have p2 : (n + 2 : ℚ) ≠ 0 := by positivity
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff p1]
  apply mul_right_cancel₀ p2
  linear_combination (-2) * q3 - 2 * q1 + (2 * n + 2) * q2

lemma coeff_rec (r k : ℕ) : coeff (r + 2) k = coeff (r + 1) (k + 1) - coeff r (k + 1) := by
  unfold coeff
  have e1 : 2 * k + (r + 2) = 2 * k + r + 2 := by ring
  have e2 : 2 * (k + 1) + (r + 1) = 2 * k + r + 2 + 1 := by ring
  have e3 : 2 * (k + 1) + r = 2 * k + r + 2 := by ring
  rw [e1, e2, e3]
  generalize hm : 2 * k + r + 2 = m
  have h1 : (m + 1) * m.choose k = (m + 1).choose (k + 1) * (k + 1) := Nat.add_one_mul_choose_eq _ _
  have h2 : m.choose (k + 1) * (k + 1) = m.choose k * (m - k) := Nat.choose_succ_right_eq _ _
  have q1 : ((m : ℚ) + 1) * m.choose k = (m + 1).choose (k + 1) * (k + 1) := by exact_mod_cast h1
  have q2 : (m.choose (k + 1) : ℚ) * (k + 1) = m.choose k * (m - k) := by
    have : ((m - k : ℕ) : ℚ) = m - k := by rw [Nat.cast_sub (by omega)]
    rw [← this]; exact_mod_cast h2
  have hmq : (2 * k + r + 2 : ℚ) = m := by exact_mod_cast hm
  have p1 : (m : ℚ) ≠ 0 := by
    have : 0 < m := by omega
    positivity
  have p2 : (m + 1 : ℚ) ≠ 0 := by positivity
  have p3 : (k + 1 : ℚ) ≠ 0 := by positivity
  have s1 : ((m + 1).choose (k + 1) : ℚ) = ((m : ℚ) + 1) * m.choose k / (k + 1) := by
    rw [eq_div_iff p3, q1]
  have s2 : (m.choose (k + 1) : ℚ) = m.choose k * (m - k) / (k + 1) := by
    rw [eq_div_iff p3, q2]
  rw [s1, s2]
  push_cast
  field_simp
  rw [← hmq]; ring

lemma coeff_one (n : ℕ) : coeff 1 (n + 1) = b n 0 := by
  rw [← coeff_two]
  unfold coeff
  rw [show 2 * (n + 1) + 1 = 2 * n + 2 + 1 by ring]
  have h1 : (2 * n + 2 + 1) * (2 * n + 2).choose n = (2 * n + 2 + 1).choose (n + 1) * (n + 1) :=
    Nat.add_one_mul_choose_eq _ _
  have q1 : ((2 * n + 2 : ℚ) + 1) * (2 * n + 2).choose n = (2 * n + 2 + 1).choose (n + 1) * (n + 1) := by
    exact_mod_cast h1
  push_cast
  field_simp
  linear_combination (-1) * q1

lemma coeff_three (n : ℕ) : coeff 3 n = b (n + 1) 0 - b n 0 := by
  rw [coeff_rec 1, coeff_two, coeff_one]

lemma coeff_four (n : ℕ) : coeff 4 n = b (n + 2) 0 - 2 * b (n + 1) 0 := by
  rw [coeff_rec 2, coeff_three, coeff_two]; ring

noncomputable def B (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i k => b i k
def Jm (c : ℚ) (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i k => J c i k

lemma det_B (n : ℕ) : (B n).det = 1 := by
  rw [det_of_isLowerTriangular]
  · exact prod_eq_one fun i _ => b_diag i
  · intro i k h; exact b_zero_of_lt h

lemma BBt (n : ℕ) (i j : Fin n) : (B n * (B n)ᵀ) i j = b (i + j) 0 := by
  rw [mul_apply, ← gram' i j n i.2, ← Fin.sum_univ_eq_sum_range (fun k => b i k * b j k)]; rfl

lemma BJ (n : ℕ) (i k : Fin n) : (B n * Jm 2 n) i k = b (i + 1) k := by
  rw [mul_apply, b_row n i k i.2 k.2, ← Fin.sum_univ_eq_sum_range (fun l => b i l * J 2 l k)]; rfl

lemma BJBt (n : ℕ) (i j : Fin n) : (B n * Jm 2 n * (B n)ᵀ) i j = b (i + j + 1) 0 := by
  rw [mul_apply]
  simp_rw [BJ, transpose_apply]
  have := gram' j (i + 1) n j.2
  rw [show (j : ℕ) + (i + 1) = i + j + 1 by ring, ← Fin.sum_univ_eq_sum_range (fun k => b j k * b (i+1) k)] at this
  rw [← this]; exact sum_congr rfl fun k _ => mul_comm _ _

lemma Jsymm (c : ℚ) (n : ℕ) : (Jm c n)ᵀ = Jm c n := by
  ext i k; simp only [transpose_apply, Jm, J, eq_comm (a := (k : ℕ)) (b := (i : ℕ)), or_comm]

lemma Jadd (c d : ℚ) (n : ℕ) : Jm (c + d) n = Jm c n + d • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  ext i k
  simp only [Jm, J, Matrix.add_apply, Matrix.smul_apply, one_apply, Fin.ext_iff, smul_eq_mul]
  split_ifs <;> simp

lemma det_conj (n : ℕ) (S : Matrix (Fin n) (Fin n) ℚ) : (B n * S * (B n)ᵀ).det = S.det := by
  rw [det_mul, det_mul, det_transpose, det_B]; ring

lemma hankel_two (n : ℕ) : hankel 2 n = 1 := by
  have : (Matrix.of fun i j : Fin n => coeff 2 (i.val + j.val)) = B n * 1 * (B n)ᵀ := by
    ext i j; rw [of_apply, mul_one, BBt, coeff_two]
  unfold hankel; rw [this, det_conj, det_one]

lemma hankel_three (n : ℕ) : hankel 3 n = (Jm 1 n).det := by
  have : (Matrix.of fun i j : Fin n => coeff 3 (i.val + j.val)) = B n * Jm 1 n * (B n)ᵀ := by
    have h : Jm 1 n = Jm 2 n + (-1 : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      rw [← Jadd]; norm_num
    ext i j
    rw [of_apply, h, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, BJBt, coeff_three, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, Matrix.smul_apply, BBt]
    simp; ring
  unfold hankel; rw [this, det_conj]

/-- the corner correction -/
def E (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => if i = Fin.last n ∧ j = Fin.last n then 1 else 0

lemma hankel_four (n : ℕ) : hankel 4 (n + 1) = (Jm 2 (n + 1) * Jm 0 (n + 1) + E n).det := by
  have h : Jm 0 (n + 1) = Jm 2 (n + 1) + (-2 : ℚ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) := by
    rw [← Jadd]; norm_num
  have hE : ∀ i j : Fin (n + 1), (B (n + 1) * E n * (B (n + 1))ᵀ) i j = b i n * b j n := by
    intro i j
    have h1 : ∀ k, (B (n + 1) * E n) i k = if k = Fin.last n then b i n else 0 := by
      intro k
      rw [mul_apply, sum_eq_single (Fin.last n)]
      · by_cases hk : k = Fin.last n <;> simp [E, hk, B]
      · intro l _ hl; simp [E, hl]
      · simp
    rw [mul_apply, sum_eq_single (Fin.last n)]
    · rw [h1]; simp [B]
    · intro l _ hl; rw [h1]; simp [hl]
    · simp
  have hJJ : ∀ i j : Fin (n + 1), (B (n + 1) * (Jm 2 (n + 1) * Jm 2 (n + 1)) * (B (n + 1))ᵀ) i j
      = b (i + j + 2) 0 - b i n * b j n := by
    intro i j
    have h1 : B (n + 1) * (Jm 2 (n + 1) * Jm 2 (n + 1)) * (B (n + 1))ᵀ =
        (B (n + 1) * Jm 2 (n + 1)) * (B (n + 1) * Jm 2 (n + 1))ᵀ := by
      rw [transpose_mul, Jsymm]; simp only [Matrix.mul_assoc]
    rw [h1, mul_apply]
    simp_rw [transpose_apply, BJ]
    rw [Fin.sum_univ_eq_sum_range (fun k => b (i + 1) k * b (j + 1) k)]
    have h2 := gram' (i + 1) (j + 1) (n + 2) (by omega)
    rw [sum_range_succ, show (i : ℕ) + 1 + (j + 1) = i + j + 2 by ring] at h2
    have h3 : ∀ i : Fin (n + 1), b (i + 1) (n + 1) = b i n := by
      intro i
      rw [b_succ_succ, b_zero_of_lt (k := n + 1) (by omega), b_zero_of_lt (k := n + 2) (by omega)]; ring
    rw [h3, h3] at h2; linarith
  have : (Matrix.of fun i j : Fin (n + 1) => coeff 4 (i.val + j.val)) =
      B (n + 1) * (Jm 2 (n + 1) * Jm 0 (n + 1) + E n) * (B (n + 1))ᵀ := by
    ext i j
    rw [of_apply, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hE, h, Matrix.mul_add, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_apply, hJJ, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      mul_one, BJBt, coeff_four]
    simp; ring
  unfold hankel; rw [this, det_conj]

lemma det_J (c : ℚ) (n : ℕ) : (Jm c (n + 2)).det = c * (Jm c (n + 1)).det - (Jm c n).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, sum_eq_zero]
  · have h1 : (Jm c (n + 2)).submatrix Fin.succ (Fin.succAbove 0) = Jm c (n + 1) := by
      ext i k; simp [Jm, J]
    have h2 : ((Jm c (n + 2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det = (Jm c n).det := by
      rw [det_succ_column_zero, Fin.sum_univ_succ, sum_eq_zero]
      · have : ((Jm c (n + 2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).submatrix
            (Fin.succAbove 0) Fin.succ = Jm c n := by
          ext i k
          simp [Jm, J, Fin.succAbove, Fin.lt_def]
        rw [this]; simp [Jm, J, Fin.succAbove, Fin.lt_def]
      · intro i _
        simp [Jm, J, Fin.succAbove, Fin.lt_def]
    rw [h1, h2]; simp [Jm, J]; ring
  · intro i _
    simp [Jm, J]

lemma det_J0 (c : ℚ) : (Jm c 0).det = 1 := det_isEmpty
lemma det_J1 (c : ℚ) : (Jm c 1).det = c := by simp [Jm, J]

lemma det_two (n : ℕ) : (Jm 2 n).det = n + 1 ∧ (Jm 2 (n + 1)).det = n + 2 := by
  induction n with
  | zero => rw [det_J0, det_J1]; norm_num
  | succ n ih => refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩; rw [det_J, ih.1, ih.2]; push_cast; ring

lemma det_zero (n : ℕ) : (Jm 0 (2 * n)).det = (-1) ^ n ∧ (Jm 0 (2 * n + 1)).det = 0 := by
  induction n with
  | zero => exact ⟨by simpa using det_J0 0, by simpa using det_J1 0⟩
  | succ n ih =>
    have h1 : (Jm 0 (2 * n + 2)).det = (-1) ^ (n + 1) := by rw [det_J, ih.1, ih.2]; ring
    refine ⟨h1, ?_⟩
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, det_J, ih.2]; ring

lemma det_one' (n : ℕ) : (Jm 1 (3 * n + 1)).det = (-1) ^ n ∧ (Jm 1 (3 * n + 2)).det = 0 ∧
    (Jm 1 (3 * n + 3)).det = -(-1) ^ n := by
  have step : ∀ n, (Jm 1 (3 * n + 1)).det = (-1) ^ n ∧ (Jm 1 (3 * n + 2)).det = 0 →
      (Jm 1 (3 * n + 3)).det = -(-1) ^ n := by
    intro n h; rw [show 3 * n + 3 = 3 * n + 1 + 2 by ring, det_J, h.1, h.2]; ring
  have : (Jm 1 (3 * n + 1)).det = (-1) ^ n ∧ (Jm 1 (3 * n + 2)).det = 0 := by
    induction n with
    | zero => exact ⟨by simpa using det_J1 1, by
        rw [show 3 * 0 + 2 = 0 + 2 by ring, det_J, det_J0, zero_add, det_J1]; norm_num⟩
    | succ n ih =>
      have h3 := step n ih
      have h4 : (Jm 1 (3 * (n + 1) + 1)).det = (-1) ^ (n + 1) := by
        rw [show 3 * (n + 1) + 1 = 3 * n + 2 + 2 by ring, det_J, ih.2, h3]; ring
      refine ⟨h4, ?_⟩
      rw [show 3 * (n + 1) + 2 = 3 * n + 3 + 2 by ring, det_J, h3]
      rw [show 3 * n + 3 + 1 = 3 * (n + 1) + 1 by ring, h4]; ring
  exact ⟨this.1, this.2, step n this⟩

lemma corner (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    (M + E n).det = M.det + (M.submatrix Fin.castSucc Fin.castSucc).det := by
  have h1 : M + E n = M.updateRow (Fin.last n) (M (Fin.last n) + Pi.single (Fin.last n) 1) := by
    ext i j
    by_cases hi : i = Fin.last n
    · subst hi; by_cases hj : j = Fin.last n <;> simp [E, hj]
    · simp [E, hi]
  rw [h1, det_updateRow_add, updateRow_eq_self, ← adjugate_apply, adjugate_fin_succ_eq_det_submatrix]
  congr 1
  simp [Fin.succAbove_last, ← two_mul]

lemma trunc (n : ℕ) : (Jm 2 (n + 2) * Jm 0 (n + 2)).submatrix Fin.castSucc Fin.castSucc =
    Jm 2 (n + 1) * Jm 0 (n + 1) + E n := by
  ext i j
  rw [submatrix_apply, mul_apply, Fin.sum_univ_castSucc, Matrix.add_apply, mul_apply]
  congr 1
  have hi := i.2
  have hj := j.2
  simp only [Jm, J, E, Fin.val_castSucc, Fin.val_last, Fin.ext_iff]
  rw [if_neg (by omega), if_neg (show ¬ n + 1 = (j : ℕ) by omega)]
  by_cases h1 : (i : ℕ) = n <;> by_cases h2 : (j : ℕ) = n <;> simp [h1, h2] <;> omega

lemma h4_rec (n : ℕ) : hankel 4 (n + 2) =
    (Jm 2 (n + 2)).det * (Jm 0 (n + 2)).det + hankel 4 (n + 1) := by
  rw [hankel_four (n + 1), corner, det_mul, trunc, ← hankel_four]

lemma h4 (n : ℕ) : hankel 4 (2 * n + 1) = (-1) ^ n * (n + 1) ∧
    hankel 4 (2 * n + 2) = -(-1) ^ n * (n + 2) := by
  have step : ∀ n, hankel 4 (2 * n + 1) = (-1) ^ n * (n + 1) →
      hankel 4 (2 * n + 2) = -(-1) ^ n * (n + 2) := by
    intro n h
    rw [h4_rec, h, (det_two (2 * n + 1)).2, show 2 * n + 2 = 2 * (n + 1) by ring,
      (det_zero (n + 1)).1]; push_cast; ring
  have : hankel 4 (2 * n + 1) = (-1) ^ n * (n + 1) := by
    induction n with
    | zero =>
      have : hankel 4 1 = 1 := by unfold hankel; rw [det_unique]; simp [coeff]
      simpa using this
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, h4_rec]
      rw [show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by ring, (det_zero (n + 1)).2,
        show 2 * n + 1 + 1 = 2 * n + 2 by ring, step n ih]; push_cast; ring
  exact ⟨this, step n this⟩

lemma rep0 (c : ℚ) (hc : c ≠ 0) (f : ℕ → ℚ) (h : ∀ n, f n = c) : represented 0 f :=
  ⟨Polynomial.C c, by simpa using Polynomial.degree_C hc, fun n => by rw [h]; simp⟩

lemma sgn (n : ℕ) : ((-1 : ℚ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num

end HankelCat

open HankelCat in
theorem OMA.solution : type_of% @OMA.S_arxiv_1811_00248_c2.main := by
  refine ⟨⟨rep0 1 one_ne_zero _ fun n => ?_, rep0 (-1) (by norm_num) _ fun n => ?_,
    rep0 1 one_ne_zero _ fun n => hankel_two _, ?_, ?_⟩, fun n => ?_⟩
  · rw [hankel_three, (det_one' n).1, sgn]
  · rw [hankel_three, (det_one' n).2.2]; linear_combination -sgn n
  · refine ⟨Polynomial.X + Polynomial.C 1, by exact_mod_cast Polynomial.degree_X_add_C (1:ℚ), fun n => ?_⟩
    beta_reduce; rw [(h4 n).1]; simp; linear_combination (-(n:ℚ) - 1) * sgn n
  · refine ⟨-(Polynomial.X + Polynomial.C 2), by
      rw [Polynomial.degree_neg]; exact_mod_cast Polynomial.degree_X_add_C (2:ℚ), fun n => ?_⟩
    beta_reduce; rw [(h4 n).2]; simp; linear_combination ((n:ℚ) + 2) * sgn n
  · simp only [hankel_three]
    exact ⟨(det_one' n).1, (det_one' n).2.1, (det_one' n).2.2, hankel_two _, (h4 n).1, (h4 n).2⟩
