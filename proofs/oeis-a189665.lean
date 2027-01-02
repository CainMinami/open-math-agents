import OMAStatements.S_oeis_a189665

namespace OMA.S_oeis_a189665

lemma iterA_succ (k : ℕ) : iterA (k + 1) = (iterA k).flatMap sigma :=
  Function.iterate_succ_apply' ..

lemma iterB_succ (k : ℕ) : iterB (k + 1) = (iterB k).flatMap tau :=
  Function.iterate_succ_apply' ..

lemma conj (v : List ℕ) : 1 :: (v.flatMap fun x => [1 - x, x]).flatMap tau =
    (v.flatMap sigma).flatMap (fun x => [1 - x, x]) ++ [1] := by
  induction v with
  | nil => rfl
  | cons x v ih => rcases x with _ | x <;> simp [tau, sigma, ← ih]

lemma key (k : ℕ) : iterB (k + 1) ++ [0] = 0 :: (iterA k).flatMap fun x => [1 - x, x] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply List.append_cancel_right (bs := [1])
    rw [iterB_succ, iterA_succ, List.cons_append, ← conj, List.append_assoc]
    simpa [tau] using congrArg (List.flatMap tau) ih

lemma len (k : ℕ) : k < (iterA k).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h (x) : (sigma x).length = 3 := by cases x <;> rfl
    simp [iterA_succ, List.length_flatMap, h]; omega

lemma val (j : ℕ) : A284775 (j + 1) = (0 :: (iterA j).flatMap fun x => [1 - x, x]).getD j 0 := by
  have := congrArg List.length (key j)
  simp at this
  rw [← key, List.getD_append _ _ _ _ (by have := len j; omega)]
  rfl

lemma mu (v : List ℕ) (k : ℕ) (h : k < v.length) :
    (v.flatMap fun x => [1 - x, x]).getD (2 * k) 0 = 1 - v.getD k 0 ∧
      (v.flatMap fun x => [1 - x, x]).getD (2 * k + 1) 0 = v.getD k 0 := by
  induction v generalizing k with
  | nil => simp at h
  | cons x v ih => cases k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ h)

lemma z (w : List ℕ) (n : ℕ) : (w.flatMap sigma).getD (3 * n) 0 = 0 := by
  induction w generalizing n with
  | nil => rfl
  | cons x w ih => rcases x with _ | x <;> rcases n with _ | n <;> first | rfl | exact ih n

lemma no11 (w : List ℕ) (n : ℕ) :
    (w.flatMap sigma).getD n 0 + (w.flatMap sigma).getD (n + 1) 0 ≤ 1 := by
  induction w generalizing n with
  | nil => simp
  | cons x w ih =>
    have := z w 0
    rcases x with _ | x <;> rcases n with _ | _ | _ | n <;> first | exact ih n | simp_all [sigma]

lemma pre (k : ℕ) : iterA k <+: iterA (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih => simpa only [iterA_succ] using ih.flatMap sigma

lemma ag {k K : ℕ} (h : k < K) : (iterA K).getD k 0 = A189664 (k + 1) := by
  obtain ⟨t, ht⟩ := Nat.rel_of_forall_rel_succ_of_le (· <+: ·) pre (show k + 1 ≤ K from h)
  rw [← ht]
  exact List.getD_append _ _ _ _ (by have := len (k + 1); omega)

lemma two (k : ℕ) : A189664 k + A189664 (k + 1) ≤ 1 := by
  cases k with
  | zero => decide
  | succ k =>
    rw [← ag (show k < k + 2 by omega), ← ag (show k + 1 < k + 2 by omega), iterA_succ (k + 1)]
    exact no11 _ _

lemma e1 (k : ℕ) : A284775 (2 * (k + 1)) = 1 - A189664 (k + 1) := by
  have hk : k < 2 * k + 1 := by omega
  rw [← ag hk, ← (mu _ k (hk.trans (len _))).1]
  exact val (2 * k + 1)

lemma e2 (k : ℕ) : A284775 (2 * k + 1) = A189664 k := by
  cases k with
  | zero => rfl
  | succ k =>
    have hk : k < 2 * k + 2 := by omega
    rw [← ag hk, ← (mu _ k (hk.trans (len _))).2]
    exact val (2 * k + 2)

lemma main_proved (n : ℕ) (_ : 1 ≤ n) : 2 * a n = A284794 n := by
  have h (i) : (1 ≤ 2 * i ∧ A284793 (2 * i) = -1) = (1 ≤ i ∧ A189664 i = 0) := by
    cases i with
    | zero => simp
    | succ i =>
      have := two (i + 1)
      rw [A284793, e2, e1]; exact propext (by omega)
  have := Nat.nth_comp_of_strictMono (p := fun j => 1 ≤ j ∧ A284793 j = -1) (n := n - 1)
    (strictMono_mul_left_of_pos two_pos) (fun j hj => by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
      · exact ⟨k, rfl⟩
      · have := two k
        rw [A284793, show 2 * k + 1 + 1 = 2 * (k + 1) from rfl, e1, e2] at hj; omega)
    (fun hf => absurd hf (Set.infinite_of_forall_exists_gt fun N => ⟨2 * (3 * N + 1), by
      exact (h _).mpr ⟨by omega, by unfold A189664; rw [iterA_succ]; exact z _ N⟩, by omega⟩))
  simp only [h] at this
  exact this

end OMA.S_oeis_a189665

theorem OMA.solution : type_of% @OMA.S_oeis_a189665.main := OMA.S_oeis_a189665.main_proved
