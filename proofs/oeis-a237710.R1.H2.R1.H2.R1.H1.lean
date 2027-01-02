import OMAReductions.R_oeis_a237710_R1_H2_R1_H2_R1

/-!
# Step H1: the range `302 < n ≤ 604`

For each `n` the table `W` gives `d` with `n - d` prime and `π(d)` a square, so `p = n - d`
works. The kernel checks the table; primality and the prime count use `Nat.decidablePrime'`.
-/

namespace A237710Step

def isP (b : ℕ) : Bool := @decide b.Prime (Nat.decidablePrime' b)

theorem of_isP {b : ℕ} (h : isP b = true) : b.Prime := @of_decide_eq_true _ (Nat.decidablePrime' b) h

def pc (m : ℕ) : ℕ := @Nat.count Nat.Prime (fun b => Nat.decidablePrime' b) (m + 1)

theorem pc_eq (m : ℕ) : pc m = Nat.primeCounting m := by
  unfold pc Nat.primeCounting Nat.primeCounting'
  congr 1

def W : List ℕ := [10,23,24,23,24,1,2,27,28,1,2,1,2,9,10,1,2,7,8,9,10,7,8,9,10,57,58,23,24,1,2,23,24,23,24,1,2,9,10,25,26,7,8,9,10,1,2,1,2,153,154,1,2,7,8,9,10,1,2,9,10,27,28,7,8,1,2,23,24,23,24,1,2,9,10,25,26,1,2,9,10,1,2,7,8,9,10,1,2,9,10,27,28,7,8,1,2,27,28,1,2,7,8,9,10,7,8,1,2,23,24,25,26,7,8,9,10,1,2,1,2,23,24,7,8,7,8,9,10,1,2,1,2,27,28,7,8,1,2,9,10,1,2,7,8,9,10,1,2,9,10,23,24,7,8,1,2,27,28,1,2,1,2,9,10,1,2,7,8,9,10,7,8,9,10,57,58,1,2,25,26,23,24,7,8,1,2,23,24,1,2,7,8,9,10,7,8,1,2,23,24,1,2,7,8,9,10,1,2,9,10,23,24,7,8,9,10,53,54,1,2,1,2,23,24,7,8,7,8,9,10,25,26,27,28,99,100,53,54,1,2,23,24,23,24,1,2,9,10,53,54,7,8,9,10,1,2,57,58,53,54,1,2,9,10,27,28,1,2,1,2,27,28,7,8,1,2,9,10,25,26,7,8,9,10,1,2,27,28,23,24,1,2,9,10,27,28,1,2,1,2,27]

def chk : Bool :=
  (List.range 302).all fun j =>
    let d := W.getD j 0
    decide (1 ≤ d) && decide (d < j + 303) && isP (j + 303 - d) &&
      decide (Nat.sqrt (pc d) * Nat.sqrt (pc d) = pc d)

set_option maxRecDepth 100000 in
theorem chk_eq : chk = true := by decide +kernel

end A237710Step

open A237710Step in
theorem OMA.solution : OMA.R_oeis_a237710_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a237710_R1_H2_R1_H2_R1.H1
  intro n h1 h2 _
  have h := chk_eq
  simp only [chk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd1, hdn⟩, hp⟩, hsq⟩ := h (n - 303) (by omega)
  have hn : n - 303 + 303 = n := by omega
  rw [hn] at hdn hp
  refine ⟨n - W.getD (n - 303) 0, of_isP hp, by omega, ?_⟩
  have e : n - (n - W.getD (n - 303) 0) = W.getD (n - 303) 0 := by omega
  rw [e, ← pc_eq]
  exact ⟨_, hsq.symm⟩
