import OMAStatements.S_oeis_a392666_c2
import Mathlib

/-!
Route. Away from the first row the recurrence holds for every k (rec), because T(n,0) = 0 and
T(n,k) = 0 for k > n. Symmetry follows by induction on n (sym). Summing rec over a row gives
S(n+1) = (7 - 5n) S(n) (Sstep), and 7 - 5n is never 0, so no row sum vanishes (Sne). For even n the
reflection k -> n + 1 - k changes the sign of (-1)^(k-1) and fixes T(n,k), so R_n(-1) = -R_n(-1).
-/

namespace P392666
open OMA.S_oeis_a392666_c2 Finset

lemma T0 (n : ℕ) : T n 0 = 0 := by cases n <;> simp [T]

lemma Tbig (n k : ℕ) (h : n < k) : T n k = 0 := by
  cases n with
  | zero => simp [T]
  | succ n => rw [T]; split_ifs <;> first | rfl | omega

lemma T1 (n : ℕ) (h : 1 ≤ n) : T n 1 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [T]

lemma Tn (n : ℕ) (h : 1 ≤ n) : T n n = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [T]

/-- The recurrence holds for every k once the row above is nonempty. -/
lemma rec (n k : ℕ) (hn : 1 ≤ n) :
    T (n + 1) k = (-5 * ((n : ℤ) + 1) + 5 * k + 1) * T n (k - 1) + (-5 * k + 6) * T n k := by
  rcases (show k = 0 ∨ k = 1 ∨ k = n + 1 ∨ (1 < k ∧ k < n + 1) ∨ n + 1 < k by omega) with
    rfl | rfl | rfl | hk | hk
  · simp [T, T0]
  · simp [T, T0, T1 n hn]
  · rw [Tbig n (n + 1) (by omega), Nat.add_sub_cancel, Tn n hn]; simp [T]
  · rw [T]; split_ifs <;> first | omega | ring
  · rw [Tbig _ _ hk, Tbig n (k - 1) (by omega), Tbig n k (by omega)]; ring

lemma sym (n : ℕ) : ∀ k, k ≤ n + 1 → T n k = T n (n + 1 - k) := by
  induction n with
  | zero => intro k _; simp [T]
  | succ n ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> decide
    rw [rec n k hn, rec n (n + 1 + 1 - k) hn]
    rcases (show k = 0 ∨ k = n + 2 ∨ (1 ≤ k ∧ k ≤ n + 1) by omega) with rfl | rfl | hk'
    · simp [T0, Tbig n (n + 2) (by omega), Tbig n (n + 1) (by omega)]
    · simp [T0, Tbig n (n + 2) (by omega), Tbig n (n + 1) (by omega)]
    · rw [ih (k - 1) (by omega), ih k (by omega),
        show n + 1 - (k - 1) = n + 1 + 1 - k by omega,
        show n + 1 + 1 - k - 1 = n + 1 - k by omega]
      push_cast [show k ≤ n + 1 + 1 by omega]
      ring

lemma IccIco (n : ℕ) : Icc 1 n = Ico 1 (n + 1) := by ext; simp

lemma Sr (n : ℕ) : S n = ∑ k ∈ range n, T n (k + 1) := by
  rw [S, IccIco, range_eq_Ico, Finset.sum_Ico_add']

lemma Rr (n : ℕ) : Rm1 n = ∑ k ∈ range n, (-1) ^ k * T n (k + 1) := by
  rw [Rm1, IccIco, range_eq_Ico]
  have := Finset.sum_Ico_add' (fun k => (-1 : ℤ) ^ (k - 1) * T n k) 0 n 1
  simp only [Nat.add_sub_cancel, zero_add] at this
  exact this.symm

lemma Sstep (n : ℕ) (hn : 1 ≤ n) : S (n + 1) = (-5 * (n : ℤ) + 7) * S n := by
  rw [Sr, Sr]
  have e : ∀ k ∈ range (n + 1), T (n + 1) (k + 1) =
      (-5 * ((n : ℤ) + 1) + 5 * ((k : ℤ) + 1) + 1) * T n k + (-5 * ((k : ℤ) + 1) + 6) * T n (k + 1) := by
    intro k _; rw [rec n (k + 1) hn]; push_cast; simp
  rw [sum_congr rfl e, sum_add_distrib, sum_range_succ', sum_range_succ, T0, Tbig n (n + 1) (by omega),
    mul_sum]
  simp only [mul_zero, add_zero]
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro k _; push_cast; ring

lemma Sne (n : ℕ) (hn : 1 ≤ n) : S n ≠ 0 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Sstep n hn]
    exact mul_ne_zero (by omega) ih

lemma altzero (n : ℕ) (he : Even n) : Rm1 n = 0 := by
  rw [Rr]
  set A := ∑ k ∈ range n, (-1 : ℤ) ^ k * T n (k + 1) with hA
  have h2 : A = -A := by
    conv_lhs => rw [hA, ← Finset.sum_range_reflect]
    rw [hA, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have hj := mem_range.1 hj
    rw [sym n (n - 1 - j + 1) (by omega), show n + 1 - (n - 1 - j + 1) = j + 1 by omega]
    have : (-1 : ℤ) ^ (n - 1 - j) = -(-1) ^ j := by
      have h : (-1 : ℤ) ^ (n - 1 - j) * (-1) ^ j = -1 := by
        rw [← pow_add, show n - 1 - j + j = n - 1 by omega]
        exact Odd.neg_one_pow (by obtain ⟨r, hr⟩ := he; exact ⟨r - 1, by omega⟩)
      have hs : ((-1 : ℤ) ^ j) * (-1) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
      linear_combination (-1 : ℤ) ^ j * h - (-1 : ℤ) ^ (n - 1 - j) * hs
    rw [this]; ring
  linarith

end P392666

open P392666 in
theorem OMA.solution : type_of% @OMA.S_oeis_a392666_c2.main := by
  refine ⟨fun n k h1 h2 => sym n k (by omega), ⟨by decide, by decide, by decide, ?_, ?_⟩,
    altzero, by decide, by decide, by decide, by decide⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Sstep m (by omega), Nat.add_sub_cancel]
    have := Sne m (by omega)
    push_cast
    field_simp
    ring
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [Sstep n (by omega), Finset.prod_Icc_succ_top (by omega), ih]
      push_cast; ring
