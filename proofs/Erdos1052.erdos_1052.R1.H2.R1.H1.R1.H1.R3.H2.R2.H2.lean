import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H2.R2
-- Credit: @josusanmartin
-- These are congruence facts: p = 3 mod 4 or 7 mod 8 forces 4 or 8 to divide p+1, and q^e = 1 mod 4 for q = 1 mod 4 or even e forces 1 + q^e = 2 mod 4.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R2.H2 := by
  intro n _
  have w (x k : ℕ) (hx : x ≠ 0) := Nat.prime_two.pow_dvd_iff_le_factorization (k := k) hx
  have v (x : ℕ) (h : x % 4 = 1) : (1 + x).factorization 2 = 1 := by
    have := w (1 + x) 1 (by omega)
    have := w (1 + x) 2 (by omega)
    omega
  refine ⟨fun p _ _ h => (w _ 2 (by omega)).1 (by omega), fun p _ _ h => (w _ 3 (by omega)).1
    (by omega), fun q _ h => v _ (by simp [Nat.pow_mod, h]), fun q hq ⟨k, hk⟩ => v _ ?_⟩
  have := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).eq_two_or_odd.resolve_left
    (Finset.ne_of_mem_erase hq)
  rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
  have : q ^ 2 % 4 = 1 := by
    rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with h | h <;> simp [Nat.pow_mod, h]
  simp [this]
