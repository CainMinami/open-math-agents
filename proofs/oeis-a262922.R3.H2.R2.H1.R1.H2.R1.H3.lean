import OMAReductions.R_oeis_a262922_R3_H2_R2_H1_R1_H2_R1


open OMA.S_oeis_a262922 in
private theorem recurrence_step262922 (R u n : ℕ) :
    sequence R u (n + 1) =
      if (sequence R u n).gcd (n + 2) = 1 then sequence R u n + (n + 2) + R
      else sequence R u n / (sequence R u n).gcd (n + 2) := by
  rfl

/-!
A local obstruction in @Deathtr0yer's period-two reduction for A262922.
Choose an even addition between two odd additions. The first addition
requires a two-step upper bound that the next two additions violate. This
is the same bound as in H2, but here no induction on the tail is needed.
-/

open OMA.S_oeis_a262922

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H1_R1_H2_R1.H3 := by
  intro R u N M _ _ hM bound odd _ often
  obtain ⟨k,hk,hg⟩ := often (M+1) (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have h := (bound (2*i+1) (by omega)).resolve_left
    (fun bad => bad (odd i (by omega)))
  have add (n : ℕ) (hn : (sequence R u n).gcd (n+2) = 1) :
      sequence R u n < sequence R u (n+1) := by
    rw [recurrence_step262922 R u n, if_pos hn]
    omega
  have a := add (2*i.succ) hg
  have b := add (2*i.succ+1) (odd i.succ (by omega))
  rw [show 2*i+1+3 = 2*i.succ+1+1 by omega, show 2*i+1+1 = 2*i.succ by omega] at h
  exact (a.trans b).not_ge h
