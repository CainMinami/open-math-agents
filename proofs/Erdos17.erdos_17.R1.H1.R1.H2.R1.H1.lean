import OMAReductions.R_Erdos17_erdos_17_R1_H1_R1_H2_R1
import Mathlib
-- Step Erdos17.erdos_17.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos17.erdos_17.R1.H1.R1.H2.R1
-- H1 := ∀ i : ℕ, 3000 < i → i ≤ 6000 → ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1.H1 := by
  intro i h1 h2
  let L := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
    89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]
  have primes : ∀ p ∈ L, p.Prime ∧ p < 158 := by decide +kernel
  have key : ∀ i ∈ List.range' 3001 3000, ∃ p ∈ L, (2 * i + p).Coprime (110).factorial := by
    decide +kernel
  obtain ⟨p, hp, c⟩ := key i (List.mem_range'_1.mpr (by omega))
  obtain ⟨hp, _⟩ := primes p hp
  refine ⟨p, hp, ?_⟩
  by_contra h'
  have := (Nat.coprime_factorial_iff (by omega)).1 c
  have := Nat.minFac_sq_le_self (by omega) h'
  nlinarith
