import OMAStatements.S_oeis_a321321_c2

open OMA.S_oeis_a321321_c2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321321_c2.main) := by
  intro h
  have ht : IsTerm 87 := by
    refine ⟨by decide, 3, by decide +kernel, ?_⟩
    intro k hk
    have check : (sums 87).all (fun x =>
        decide (x ≤ 87 ∧ (x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 16 ∨ x = 32 ∨ x = 64 → False))) = true := by
      decide +kernel
    obtain ⟨hb, hn⟩ := of_decide_eq_true (List.all_eq_true.mp check _ hk)
    have small : k < 7 := by
      by_contra! he
      have hp : (128 : ℕ) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) he
      omega
    interval_cases k <;> first | rfl | exact (hn (by decide)).elim
  exact (by decide +kernel : ¬ ((Nat.digits 2 87).sum = 2 ∨ (Nat.digits 2 87).sum = 3))
    (h 87 ht (by decide) (by decide))
