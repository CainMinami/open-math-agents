import OMAReductions.R_oeis_a031172_c2_R1

open OMA.S_oeis_a031172_c2

private def offsets (r : ℕ) :=
  (Finset.range 37).filter fun h => Nat.gcd (r+h) 210 = 1

-- The two possible starts are reflections of one another: 163 + 36 + 11 = 210.
set_option maxRecDepth 4096 in
private lemma starts : ∀ r : Fin 210,
    11 ≤ (offsets r.val).card ↔ r.val = 163 ∨ r.val = 11 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a031172_c2_R1.H1 := by
  intro r S h
  change (r.val % 3 = 1 ∧ offsets r.val = H₁) ∨ (r.val % 3 = 2 ∧ offsets r.val = H₂)
  rcases (starts r).mp h with e | e <;> rw [e] <;> decide +kernel
