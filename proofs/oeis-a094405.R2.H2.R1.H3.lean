import OMAReductions.R_oeis_a094405_R2_H2_R1
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark

/-- Terminal states are trapped: if `s N = c + N*c` with `c < N`, induction on the offset gives `s (N+k) = c + (N+k)*c` (the remainder is constantly `c`), hence `s i / i = c` for all `i ≥ N`. -/
theorem OMA.solution : OMA.R_oeis_a094405_R2_H2_R1.H3 := by
  intro s hs N c hN hc hNeq i hi
  have key : ∀ k : ℕ, s (N+k) = c + (N+k)*c := by
    intro k
    induction k with
    | zero => simpa using hNeq
    | succ k ih =>
      have hm : 2 ≤ N+k := by omega
      have hcm : c < N+k := by omega
      have step := hs (N+k) hm
      rw [show N+(k+1) = (N+k)+1 by omega, step, ih]
      have hmod : (c + (N+k)*c) % (N+k) = c := by
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt hcm
      rw [hmod]
      ring
  obtain ⟨k, rfl⟩ : ∃ k, i = N+k := ⟨i-N, by omega⟩
  rw [key k]
  have hpos : 0 < N+k := by omega
  have hcm : c < N+k := by omega
  rw [Nat.add_mul_div_left c c hpos, Nat.div_eq_of_lt hcm, zero_add]
