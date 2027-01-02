import OMAStatements.S_oeis_a327035_c2

-- Upstream: lefttosolve statements/oeis-a327035-c2.lean (declaration OMA.S_oeis_a327035_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof: a(3k) = a(3k+1) = F(k+1) and a(3k+2) = F(k) for every k (also for k = 0 from the prefix).
-- (1) is then immediate, and (2) holds since a(3(B+1)) = F(B+2) > B (le_fib_add_one, F(B+1) >= 1). (3) With B = F(k), A = F(k+1), C = F(k+2) = B + A and B <= A <= C,
-- the windows starting at 3k, 3k+1, 3k+2 are [A,A,B,C], [A,B,C,C], [B,C,C,A]; their sorted forms
-- are [B,A,A,C], [B,A,C,C], [B,A,C,C] (a sorted permutation is unique), and C = B + A in each.

open OMA.S_oeis_a327035_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a327035_c2.main := by
  have h0 : ∀ k, a (3 * k) = Nat.fib (k + 1) := by
    intro k
    rcases k with _ | k
    · rfl
    · unfold a
      rw [if_neg (by omega), if_pos (by omega)]
      congr 1
      omega
  have h1 : ∀ k, a (3 * k + 1) = Nat.fib (k + 1) := by
    intro k
    rcases k with _ | k
    · rfl
    · unfold a
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 1
      omega
  have h2 : ∀ k, a (3 * k + 2) = Nat.fib k := by
    intro k
    rcases k with _ | k
    · rfl
    · unfold a
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      congr 1
      omega
  have hsort : ∀ l c : List ℕ, c.Perm l → c.Pairwise (· ≤ ·) →
      l.insertionSort (· ≤ ·) = c := fun l c hp hc =>
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (List.pairwise_insertionSort _ l) hc ((List.perm_insertionSort _ l).trans hp.symm)
  refine ⟨fun n => ?_, fun B => ⟨3 * (B + 1), ?_⟩, fun n => ?_⟩
  · obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 :=
      ⟨n / 3, by omega⟩
    · exact ⟨_, h0 k⟩
    · exact ⟨_, h1 k⟩
    · exact ⟨_, h2 k⟩
  · rw [h0]
    have := Nat.le_fib_add_one (B + 2)
    have e : Nat.fib (B + 2) = Nat.fib B + Nat.fib (B + 1) := Nat.fib_add_two
    have e2 : Nat.fib (B + 1 + 1) = Nat.fib (B + 2) := rfl
    have hB : 1 ≤ Nat.fib (B + 1) := Nat.fib_pos.2 (by omega)
    rw [e2]
    omega
  · have hBA : ∀ k, Nat.fib k ≤ Nat.fib (k + 1) := fun k => Nat.fib_le_fib_succ
    have hC : ∀ k, Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := fun k => Nat.fib_add_two
    obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 :=
      ⟨n / 3, by omega⟩
    · have := hBA k
      have := hBA (k + 1)
      unfold window
      rw [show 3 * k + 3 = 3 * (k + 1) by ring, h0, h1, h2, h0,
        hsort _ [Nat.fib k, Nat.fib (k + 1), Nat.fib (k + 1), Nat.fib (k + 1 + 1)]
          ((List.Perm.swap (Nat.fib (k + 1)) (Nat.fib k) [Nat.fib (k + 1), Nat.fib (k + 1 + 1)]).trans
            ((List.Perm.swap (Nat.fib (k + 1)) (Nat.fib k) [Nat.fib (k + 1 + 1)]).cons _))
          (by simp [List.pairwise_cons] <;> omega)]
      exact hC k
    · have := hBA k
      have := hBA (k + 1)
      unfold window
      rw [show 3 * k + 1 + 1 = 3 * k + 2 by ring, show 3 * k + 1 + 2 = 3 * (k + 1) by ring,
        show 3 * k + 1 + 3 = 3 * (k + 1) + 1 by ring, h0, h1, h2, h1,
        hsort _ [Nat.fib k, Nat.fib (k + 1), Nat.fib (k + 1 + 1), Nat.fib (k + 1 + 1)]
          (List.Perm.swap (Nat.fib (k + 1)) (Nat.fib k) [Nat.fib (k + 1 + 1), Nat.fib (k + 1 + 1)])
          (by simp [List.pairwise_cons] <;> omega)]
      exact hC k
    · have := hBA k
      have := hBA (k + 1)
      unfold window
      rw [show 3 * k + 2 + 1 = 3 * (k + 1) by ring, show 3 * k + 2 + 2 = 3 * (k + 1) + 1 by ring,
        show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by ring, h0, h1, h2, h2,
        hsort _ [Nat.fib k, Nat.fib (k + 1), Nat.fib (k + 1 + 1), Nat.fib (k + 1 + 1)]
          (((List.Perm.swap (Nat.fib (k + 1 + 1)) (Nat.fib (k + 1)) [Nat.fib (k + 1 + 1)]).trans
            ((List.Perm.swap (Nat.fib (k + 1 + 1)) (Nat.fib (k + 1)) []).cons _)).cons _)
          (by simp [List.pairwise_cons] <;> omega)]
      exact hC k
