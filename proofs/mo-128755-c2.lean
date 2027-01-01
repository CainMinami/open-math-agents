import OMAStatements.S_mo_128755_c2

open OMA.S_mo_128755_c2

private theorem stepSum {n : ℕ} (a : Word n) (s : State n) (f : State n → ℕ) :
    (∑ t, transfer a s t * f t) = ∑ b : Bool, f (advance a s b) := by
  simp only [transfer, Matrix.of_apply, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem countPaths {n : ℕ} (a : Word n) (k : ℕ) (s : State n)
    (hs : s.2.val ≤ (distance a s.1).val) :
    (∑ t : State n, (transfer a ^ k) s t * t.2.val) =
    ∑ u : Word k, min s.2.val (minimumDistance a s.1 (List.ofFn u)) := by
  induction k generalizing s with
  | zero =>
    simp [Matrix.one_apply, ite_mul, minimumDistance, hs]
  | succ k ih =>
    rw [pow_succ', ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Bool))]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    trans ∑ t, transfer a s t * (∑ v, (transfer a ^ k) t v * v.2.val)
    · apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
    rw [stepSum]
    apply Finset.sum_congr rfl
    intro b _
    rw [ih _ (by simp [advance])]
    apply Finset.sum_congr rfl
    intro u _
    change _ = min s.2.val (minimumDistance a s.1 (List.ofFn (Fin.cons b u : Word (k+1))))
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, minimumDistance]
    have hm (x y : Fin (n+1)) : (min x y).val = min x.val y.val := by
      rcases le_total x y with h | h
      · rw [min_eq_left h, min_eq_left (show x.val ≤ y.val from h)]
      · rw [min_eq_right h, min_eq_right (show y.val ≤ x.val from h)]
    simp only [advance, hm]
    have hd (w : Word n) (l : List Bool) :
        min (distance a w).val (minimumDistance a w l) = minimumDistance a w l := by
      cases l <;> simp [minimumDistance]
    rw [min_assoc, hd, ← min_assoc, min_eq_left hs]

theorem OMA.solution : type_of% @OMA.S_mo_128755_c2.main := by
  intro n k
  unfold expectation formula
  congr 1
  simp only [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro w _
  rw [← Nat.cast_sum, ← Nat.cast_sum, countPaths _ _ _ (le_refl _), Nat.cast_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  cases List.ofFn u <;> simp [minimumDistance]
