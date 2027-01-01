import OMAStatements.S_oeis_a000364

-- Source: https://oeis.org/A000364
-- Credit: the modulus-27 counterexample in the published trureturing refutation
-- and the prior Left to Solve formalizations (incumbent blob 6e170e15f4cf).
open OMA.S_oeis_a000364

-- Compute both residues directly from the defining recurrence in the kernel.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem distinctResidues :
    ¬ Int.ModEq 27 (secantNumber 19) (secantNumber 1) := by
  cbv
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a000364.main) := by
  intro h
  obtain ⟨p, _, hd, hper⟩ := h 27 (by decide)
  obtain ⟨m, hm⟩ : p ∣ 18 := hd
  -- Start the periodic function at index 1, as in Bala's conjecture.
  have e : Int.ModEq 27 (secantNumber (m * p + 1)) (secantNumber 1) := by
    clear hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Nat.add_right_comm (m * p) p 1]
      exact (hper (m * p + 1) (by omega)).trans ih
  rw [mul_comm m p, ← hm] at e
  exact distinctResidues e
