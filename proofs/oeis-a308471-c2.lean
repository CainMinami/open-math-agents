import OMAStatements.S_oeis_a308471_c2

open OMA.S_oeis_a308471_c2

private theorem jump (x : ℕ) : 24 ≠ (Finset.Icc 1 x).lcm id := by
  intro h
  by_cases hx : 5 ≤ x
  · have d : 5 ∣ (Finset.Icc 1 x).lcm id :=
      Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by decide, hx⟩ : 5 ∈ Finset.Icc 1 x)
    rw [← h] at d
    exact (by decide : ¬ 5 ∣ 24) d
  · have hlt : x < 5 := by omega
    interval_cases x <;> revert h <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308471_c2.main) := by
  intro h
  have r : IsTerm 24 := by
    unfold IsTerm
    decide +kernel
  obtain e | ⟨k, _, e⟩ := (h 24).mp r
  · contradiction
  · exact jump _ e
