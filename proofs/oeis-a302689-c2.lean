import OMAStatements.S_oeis_a302689_c2

namespace OMA.S_oeis_a302689_c2

private def count (k b : ℕ) : ℤ :=
  ∑ x : Fin k → Diag, if valid k b x then 1 else 0

private theorem step (k b : ℕ) :
    count (k+1) b = ∑ p : Diag, if b ≤ weight p then count k (weight p) else 0 := by
  unfold count
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Diag)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases h : b ≤ weight p <;> simp [Fin.consEquiv, valid, h]

private theorem counts (k : ℕ) :
    count k 0 = 4 * 2 ^ k - k - 3 ∧
    count k 1 = 2 * 2 ^ k - 1 ∧ count k 2 = 1 := by
  induction k with
  | zero => simp [count, valid]
  | succ k ih =>
    simp only [step k, Diag, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [weight, ih.1, ih.2.1, ih.2.2, pow_succ]
    all_goals repeat' apply And.intro
    all_goals ring

end OMA.S_oeis_a302689_c2

open OMA.S_oeis_a302689_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a302689_c2.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
  unfold A258547
  rw [Nat.add_sub_cancel_left]
  change a (4 + k) = ∑ _ : Bool × Bool, count k 0
  simp [a, (counts k).1, pow_add]
  ring
