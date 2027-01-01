import OMAStatements.S_oeis_a172507_c2

open OMA.S_oeis_a172507_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a172507_c2.main := by
  have least : ∀ n a b : ℕ, 1 ≤ n → reduced n a b → IsLeast (clears n) b := by
    intro n a b _ h
    obtain ⟨hb, cop, eq⟩ := h
    have pos : 0 < scale n := by unfold scale; positivity
    constructor
    · refine ⟨hb, a - b * n, ?_⟩
      rw [Nat.sub_mul, eq, mul_add, ← mul_assoc, Nat.add_sub_cancel_left]
    · rintro k ⟨hk, m, hm⟩
      apply Nat.le_of_dvd hk
      apply cop.symm.dvd_of_dvd_mul_left
      refine ⟨k * n + m, mul_right_cancel₀ pos.ne' ?_⟩
      calc
        a * k * scale n = k * (a * scale n) := by ring
        _ = b * (k * n * scale n + k * n) := by rw [eq]; ring
        _ = b * (k * n + m) * scale n := by rw [mul_assoc b (k * n + m), add_mul, ← hm]
  refine ⟨least, ?_⟩
  intro s hs
  have h6 : s 6 = 15625 := by
    have e := congrArg (fun l : List ℕ => l[5]?) hs
    exact Option.some.inj e
  have r : reduced 6 33 5 := by
    unfold reduced scale
    decide
  exact ⟨6, by decide, 33, 5, r, least 6 33 5 (by decide) r, by omega⟩
