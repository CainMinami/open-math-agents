import OMAReductions.R_oeis_a269304_R3_H1_R1_H2_R1_H2_R1

/-! Every start from 305 to 609 hits 993 within 52 steps, irrespective
of congruences, divisors, or whether the starting value is a power of two. -/

open OMA.S_oeis_a269304

private def hits : ℕ → ℕ → Bool
  | 0, m => m == 993
  | k+1, m => m == 993 || hits k (step m)

private theorem sound (k m : ℕ) (h : hits k m = true) :
    ∃ i ≤ k, (step^[i]) m = 993 := by
  induction k generalizing m with
  | zero =>
    exact ⟨0, le_rfl, eq_of_beq h⟩
  | succ k ih =>
    rw [hits, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, eq_of_beq h⟩
    obtain ⟨i,hi,he⟩ := ih _ h
    exact ⟨i+1, Nat.succ_le_succ hi, he⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem checked : ∀ i : Fin 305, hits 52 (305+i.val) = true := by decide +kernel

private theorem reach (m : ℕ) (lo : 305 ≤ m) (hi : m ≤ 609) :
    ∃ i ≤ 52, (step^[i]) m = 993 := by
  apply sound
  have h := checked ⟨m-305,by omega⟩
  change hits 52 (305+(m-305)) = true at h
  rwa [Nat.add_sub_of_le lo] at h

theorem OMA.solution : OMA.R_oeis_a269304_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi _ _ _
  obtain ⟨i,_,a⟩ := reach m lo (by omega)
  obtain ⟨j,_,b⟩ := reach (m+1) (by omega) (by omega)
  exact ⟨i,j,a.trans b.symm⟩

