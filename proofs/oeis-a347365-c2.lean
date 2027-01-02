import OMAStatements.S_oeis_a347365_c2

open OMA.S_oeis_a347365_c2

private theorem evenTerm (n : ℕ) : a (2*n) = 2*(n : ℤ) := by
  simp [a, pow_mul]

private theorem oddTerm (n : ℕ) : a (2*n+1) = 3*(2*(n : ℤ)+1) := by
  simp [a, pow_succ, pow_mul] <;> ring

private theorem stepSum (n : ℕ) : partialSum (n+1) = partialSum n + a (n+1) :=
  Finset.sum_range_succ _ _

private theorem evenSum (n : ℕ) : partialSum (2*n) = (n : ℤ)*(4*n+1) := by
  induction n with
  | zero => simp [partialSum, a]
  | succ n ih =>
    rw [Nat.mul_succ, stepSum, stepSum, ih, oddTerm,
      show 2*n+1+1 = 2*(n+1) by omega, evenTerm]
    push_cast
    ring

private theorem oddSum (n : ℕ) : partialSum (2*n+1) = ((n : ℤ)+1)*(4*n+3) := by
  rw [stepSum, evenSum, oddTerm]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a347365_c2.main := by
  refine ⟨strictMono_nat_of_lt_succ ?_, ?_, ?_⟩
  · intro n
    rw [stepSum]
    rcases show n+1 = 2*((n+1)/2) ∨ n+1 = 2*((n+1)/2)+1 by omega with h | h
    · rw [h, evenTerm]
      omega
    · rw [h, oddTerm]
      omega
  · intro m
    constructor
    · rintro ⟨n, rfl⟩
      obtain ⟨q, h⟩ : ∃ q, n = 2*q ∨ n = 2*q+1 := ⟨n/2, by omega⟩
      rcases h with rfl | rfl
      · refine ⟨4*q, ?_⟩
        rw [evenSum]
        push_cast
        ring
      · refine ⟨4*q+3, ?_⟩
        rw [oddSum]
        push_cast
        ring
    · rintro ⟨k, hk⟩
      obtain ⟨q, h⟩ : ∃ q, k = 4*q ∨ k = 4*q+1 ∨ k = 4*q+2 ∨ k = 4*q+3 :=
        ⟨k/4, by omega⟩
      rcases h with rfl | rfl | rfl | rfl <;> push_cast at hk
      · refine ⟨2*q, ?_⟩
        rw [evenSum]
        linarith
      · ring_nf at hk
        omega
      · ring_nf at hk
        omega
      · refine ⟨2*q+1, ?_⟩
        rw [oddSum]
        linarith
  · intro n
    rw [show 6*n+1 = 2*(3*n)+1 by omega, show 6*n+5 = 2*(3*n+2)+1 by omega,
      oddTerm, oddTerm]
    push_cast
    omega
