import OMAStatements.S_oeis_a104863_c2

open OMA.S_oeis_a104863_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a104863_c2.main := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [Nat.add_comm (a (k+2) ^ 2)]
    rfl
  · decide +kernel
  · intro h
    have bad := h 17 (by decide)
    exact (by decide +kernel : a 17 ≠ a (17-2) + a (17-4) + 1) bad
  · intro h
    have bad := h 33 (by decide)
    exact (by decide +kernel : a 33 + 1 ≠ a (33-2) + a (33-4)) bad
  · intro h
    have bad := h 16 (by decide)
    exact (by decide +kernel : a 33 ≠ 4*Nat.fib 16 + 25*Nat.fib 17 + 1) bad
  · intro h
    have bad := h 19 (by decide)
    exact (by decide +kernel : a 40 ≠ 8*Nat.fib 19 + 30*Nat.fib 20 + 1) bad
