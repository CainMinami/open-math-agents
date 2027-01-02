import OMAStatements.S_mo_215359_c2

theorem OMA.solution : type_of% @OMA.S_mo_215359_c2.main := by
  refine ⟨[.totient, .ratio], fun m => ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℚ)),
    List.cons_ne_nil _ _, rfl, rfl, ?_⟩
  intro m hm
  have h : (m : ℚ) ≠ 0 := by positivity
  rw [Nat.totient_eq_mul_prod_factors, mul_comm, mul_div_cancel_right₀ _ h]
  simp only [one_div]
