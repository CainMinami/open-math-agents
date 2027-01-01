import OMAStatements.S_oeis_a227369_c2

open OMA.S_oeis_a227369_c2

/- Build a single run of ones by appending a low bit. The decoder
then increments its initial part once for each extra bit. -/
private theorem runCode (n : ℕ) :
    ∃ c : ℕ, c % 2 = 1 ∧ ∀ p, decode c p = p + n := by
  induction n with
  | zero =>
    refine ⟨1, rfl, fun p => ?_⟩
    rw [decode]
    simp [show ∀ q, decode 0 q = 0 from fun q => by rw [decode]; simp]
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨2*c+1, by omega, fun p => ?_⟩
    rw [decode, if_neg (by omega), show (2*c+1)/2 = c by omega,
      if_pos (by omega), h]
    omega

private theorem represents (v : ℕ) : partitionSum (leastCode v) = v := by
  apply Nat.sInf_mem (s := {i | partitionSum i = v})
  cases v with
  | zero => exact ⟨0, by change decode 0 1 = 0; rw [decode]; simp⟩
  | succ n =>
    obtain ⟨c, _, h⟩ := runCode n
    exact ⟨c, (h 1).trans (Nat.add_comm 1 n)⟩

private theorem manyFirsts : (Set.ofPred firstAt).Infinite := by
  have inj : Function.Injective leastCode :=
    Function.LeftInverse.injective (show Function.LeftInverse partitionSum leastCode from represents)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨v, rfl⟩
  intro j hj he
  exact hj.not_ge (Nat.sInf_le (s := {i | partitionSum i = v}) (he.trans (represents v)))

theorem OMA.solution : type_of% @OMA.S_oeis_a227369_c2.main := by
  intro n
  have hf : firstAt (newPosition n) := Nat.nth_mem_of_infinite manyFirsts n
  apply le_antisymm
  · exact le_of_not_gt fun h => hf _ h (represents (newSum n))
  · exact Nat.sInf_le (s := {i | partitionSum i = newSum n}) (show partitionSum (newPosition n) = newSum n from rfl)
