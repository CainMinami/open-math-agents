import OMAStatements.S_oeis_a227369_c2

open OMA.S_oeis_a227369_c2

private theorem decode_ones (k part : ℕ) :
    decode (2 ^ (k + 1) - 1) part = part + k := by
  induction k generalizing part with
  | zero =>
      rw [show 2 ^ (0 + 1) - 1 = 1 by decide, decode.eq_def]
      simp [decode.eq_def 0 part]
  | succ k ih =>
      have hp : 2 ≤ (2 : ℕ) ^ (k + 1) := by
        rw [pow_succ]
        have : 0 < (2 : ℕ) ^ k := by positivity
        omega
      have hcode : 2 ^ (k + 1 + 1) - 1 = 2 * (2 ^ (k + 1) - 1) + 1 := by
        rw [pow_succ (2 : ℕ) (k + 1)]
        omega
      have hodd : (2 ^ (k + 1) - 1 : ℕ) % 2 = 1 := by
        rw [pow_succ]
        have : 0 < (2 : ℕ) ^ k := by positivity
        omega
      rw [hcode, decode.eq_def]
      have hdiv : (2 * (2 ^ (k + 1) - 1) + 1) / 2 = (2 : ℕ) ^ (k + 1) - 1 := by omega
      rw [if_neg (by omega), hdiv, if_pos (by omega), ih]
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a227369_c2.main := by
  classical
  have hex (v : ℕ) : ∃ i, partitionSum i = v := by
    cases v with
    | zero => exact ⟨0, by simp [partitionSum, decode.eq_def 0 1]⟩
    | succ k =>
      exact ⟨2 ^ (k + 1) - 1, by simpa [partitionSum, Nat.add_comm] using decode_ones k 1⟩
  have hfirst (v : ℕ) : firstAt (Nat.find (hex v)) := by
    intro j hj he
    rw [Nat.find_spec (hex v)] at he
    exact (Nat.find_min (hex v) hj) he
  have hinf : Set.Infinite {i | firstAt i} := by
    apply Set.infinite_of_injective_forall_mem (f := fun v => Nat.find (hex v))
    · intro a b hab
      calc
        a = partitionSum (Nat.find (hex a)) := (Nat.find_spec (hex a)).symm
        _ = partitionSum (Nat.find (hex b)) := congrArg partitionSum hab
        _ = b := Nat.find_spec (hex b)
    · exact hfirst
  intro n
  have hn : firstAt (newPosition n) := Nat.nth_mem_of_infinite hinf n
  unfold leastCode newSum
  symm
  apply le_antisymm
  · exact Nat.sInf_le (Set.mem_setOf_eq.mpr rfl)
  · have hmem : sInf {i | partitionSum i = partitionSum (newPosition n)} ∈
        {i | partitionSum i = partitionSum (newPosition n)} := Nat.sInf_mem ⟨newPosition n, rfl⟩
    exact le_of_not_gt (fun hlt => hn _ hlt hmem)
