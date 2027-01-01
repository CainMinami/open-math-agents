import OMAStatements.S_mo_301011_c2

namespace OMA.S_mo_301011_c2

private def digitRoot (n : ℕ) := (rootPred n).1 + 1

private theorem root_bounds (m : ℕ) (hm : 0 < m) :
    digitRoot m ^ 2 ≤ m ∧ m < (digitRoot m + 1) ^ 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 4
    · rw [digitRoot, rootPred.eq_1, if_pos h]
      exact ⟨hm, h⟩
    obtain ⟨lo, hi⟩ := ih (m / 4) (by omega) (by omega)
    unfold digitRoot at lo hi ⊢
    have hl : 4 * ((rootPred (m / 4)).1 + 1) ^ 2 ≤ m := by omega
    have hu : m < 4 * ((rootPred (m / 4)).1 + 1 + 1) ^ 2 := by omega
    rw [rootPred.eq_1 m, if_neg h]
    dsimp only
    split <;> constructor <;> nlinarith

private theorem trial_bound (m : ℕ) (hm : 4 ≤ m) :
    (2 * (rootPred (m / 4)).1 + 1 + 2) ^ 2 ≤ 4 * m := by
  have hlo := (root_bounds (m / 4) (by omega)).1
  unfold digitRoot at hlo
  have hl : 4 * ((rootPred (m / 4)).1 + 1) ^ 2 ≤ m := by omega
  nlinarith [Nat.zero_le (rootPred (m / 4)).1]

private theorem root_cost (k m : ℕ) (h : m < 2 ^ k) :
    (rootPred m).2 ≤ 8 * k + 1 := by
  induction k generalizing m with
  | zero =>
    rw [rootPred.eq_1, if_pos (show m < 4 by simp at h; omega)]
  | succ k ih =>
    rw [rootPred.eq_1]
    split
    · dsimp only
      omega
    · rw [pow_succ] at h
      have := ih (m / 4) (by omega)
      dsimp only
      omega

private def remSq (n : ℕ) := n - digitRoot n ^ 2

private theorem greedy_step {n : ℕ} (hn : 0 < n) :
    greedy n = (digitRoot n :: (greedy (remSq n)).1,
      (greedy (remSq n)).2 + (rootPred n).2 + 6) := by
  rw [greedy.eq_1 n, if_neg hn.ne']
  simp only [digitRoot, remSq, pow_two]

private theorem rem_lt {n : ℕ} (hn : 0 < n) : remSq n < n := by
  unfold remSq digitRoot
  exact Nat.sub_lt hn (by positivity)

private theorem exact_sum (n : ℕ) : squareSum (greedy n).1 = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · subst n
      rw [greedy.eq_1, if_pos rfl]
      simp [squareSum]
    have hn : 0 < n := by omega
    have hs := ih (remSq n) (rem_lt hn)
    rw [greedy_step hn]
    simp only [squareSum, List.map_cons, List.sum_cons] at hs ⊢
    rw [hs, remSq, Nat.cast_sub (root_bounds n hn).1, Nat.cast_pow]
    ring

/-- 一轮后，控制输入位数的参数至少减半。 -/
private theorem rem_size {n k : ℕ} (hn : 0 < n) (hk : n < 2 ^ (k + 3)) :
    remSq n < 2 ^ (k / 2 + 3) := by
  obtain ⟨lo, hi⟩ := root_bounds n hn
  have hs : digitRoot n ^ 2 < (2 ^ (k / 2 + 2)) ^ 2 := by
    rw [← pow_mul]
    exact (lo.trans_lt hk).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have ha : digitRoot n < 2 ^ (k / 2 + 2) := by
    by_contra! he
    exact hs.not_ge (Nat.pow_le_pow_left he 2)
  have hr : remSq n ≤ 2 * digitRoot n := by
    unfold remSq
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith
  rw [show k / 2 + 3 = k / 2 + 2 + 1 by omega, pow_succ]
  omega

private theorem small_cost (n : ℕ) (hn : n < 8) :
    (greedy n).1.length ≤ n ∧ (greedy n).2 ≤ 32 * n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      rw [greedy.eq_1, if_pos rfl]
      exact ⟨le_rfl, le_rfl⟩
    have hp : 0 < n := by omega
    have hr := rem_lt hp
    obtain ⟨hl, ht⟩ := ih (remSq n) hr (hr.trans hn)
    have hc := root_cost 3 n hn
    rw [greedy_step hp]
    simp only [List.length_cons]
    omega

/-- 位数参数逐次减半，各次开方的费用由一个几何级数控制。 -/
private theorem greedy_cost (k n : ℕ) (hk : n < 2 ^ (k + 3)) :
    (greedy n).1.length ≤ Nat.log 2 k + 8 ∧ (greedy n).2 ≤ 80 * k + 256 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases hz : k = 0
    · subst k
      change n < 8 at hk
      obtain ⟨hl, ht⟩ := small_cost n hk
      omega
    by_cases hn : n = 0
    · subst n
      rw [greedy.eq_1, if_pos rfl]
      simp
    have hp : 0 < n := by omega
    have hr := rem_size hp hk
    obtain ⟨hl, ht⟩ := ih (k / 2) (by omega) (remSq n) hr
    have hc := root_cost (k + 3) n hk
    rw [greedy_step hp]
    simp only [List.length_cons]
    constructor
    · by_cases h : 2 ≤ k
      · rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) h]
        omega
      · rw [show k / 2 = 0 by omega] at hr
        change remSq n < 8 at hr
        have := (small_cost _ hr).1
        omega
    · omega

private theorem all_bounds (n : ℕ) :
    squareSum (greedy n).1 = (n : ℤ) ∧
    (greedy n).1.length ≤ Nat.log 2 (Nat.log 2 n) + 8 ∧
    (greedy n).2 ≤ 80 * Nat.log 2 n + 256 := by
  refine ⟨exact_sum n, greedy_cost (Nat.log 2 n) n ?_⟩
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem nonneg_iff (z : ℤ) : 0 ≤ z ↔ ∃ xs : List ℕ, squareSum xs = z := by
  constructor
  · intro hz
    exact ⟨(greedy z.toNat).1, (exact_sum z.toNat).trans (Int.toNat_of_nonneg hz)⟩
  · rintro ⟨xs, rfl⟩
    induction xs with
    | nil => simp [squareSum]
    | cons x xs ih =>
      simp only [squareSum, List.map_cons, List.sum_cons] at ih ⊢
      exact add_nonneg (sq_nonneg _) ih

private theorem subquadratic (c : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * (greedy n).2 < (Nat.log 2 n) ^ 2 := by
  refine ⟨2 ^ (c * 336 + 1), ?_⟩
  intro n hn
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have ht := (all_bounds n).2.2
  calc
    c * (greedy n).2 ≤ c * (336 * Nat.log 2 n) := Nat.mul_le_mul_left _ (by omega)
    _ = c * 336 * Nat.log 2 n := (Nat.mul_assoc ..).symm
    _ < (Nat.log 2 n) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_right hl (by omega)

end OMA.S_mo_301011_c2

open OMA.S_mo_301011_c2

theorem OMA.solution : type_of% @OMA.S_mo_301011_c2.main :=
  ⟨nonneg_iff, trial_bound, all_bounds, subquadratic⟩
