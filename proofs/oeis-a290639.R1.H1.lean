import OMAReductions.R_oeis_a290639_R1

open OMA.S_oeis_a290639

/-- The empty product starts at 1, and each later product is 1 plus a prime chosen at the previous step. -/
lemma one_plus_aux (n : ℕ) : (1 + (aux n).2).Prime := by
  induction n with
  | zero =>
      simp [aux]
      exact Nat.prime_two
  | succ n ih =>
      have hP : Nat.Prime (Nat.nth Nat.Prime n) :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
      let S : Set ℕ := {k | k ≤ Nat.nth Nat.Prime n ∧ (1 + (aux n).2 * k).Prime}
      have hone : (1 : ℕ) ∈ S := by
        refine ⟨?_, ?_⟩
        · have h2 := Nat.Prime.two_le hP
          omega
        · simpa [mul_one] using ih
      have hbdd : BddAbove S := ⟨Nat.nth Nat.Prime n, fun k hk => hk.1⟩
      have hmem := Nat.sSup_mem ⟨1, hone⟩ hbdd
      have heq : (aux (n + 1)).2 = (aux n).2 * sSup S := by
        simp [aux, S]
      rw [heq]
      exact hmem.2

theorem OMA.solution : OMA.R_oeis_a290639_R1.H1 := by
  intro n
  have hP : Nat.Prime (Nat.nth Nat.Prime n) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  let S : Set ℕ := {k | k ≤ Nat.nth Nat.Prime n ∧ (1 + (aux n).2 * k).Prime}
  have hone : (1 : ℕ) ∈ S := by
    refine ⟨?_, ?_⟩
    · have h2 := Nat.Prime.two_le hP
      omega
    · simpa [mul_one] using one_plus_aux n
  have hbdd : BddAbove S := ⟨Nat.nth Nat.Prime n, fun k hk => hk.1⟩
  have hmem := Nat.sSup_mem ⟨1, hone⟩ hbdd
  have ha : a (n + 1) = sSup S := by
    simp [a, aux, S]
  constructor
  · rw [ha]
    exact le_csSup hbdd hone
  · constructor
    · rw [ha]
      exact hmem.1
    · constructor
      · rw [ha]
        exact hmem.2
      · intro k hk hp
        rw [ha]
        exact le_csSup hbdd ⟨hk, hp⟩
