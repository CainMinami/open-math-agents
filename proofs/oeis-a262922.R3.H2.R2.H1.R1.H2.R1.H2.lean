import OMAReductions.R_oeis_a262922_R3_H2_R2_H1_R1_H2_R1


open OMA.S_oeis_a262922 in
private theorem recurrence_step262922 (R u n : ℕ) :
    sequence R u (n + 1) =
      if (sequence R u n).gcd (n + 2) = 1 then sequence R u n + (n + 2) + R
      else sequence R u n / (sequence R u n).gcd (n + 2) := by
  rfl

/-!
@Deathtr0yer's period-two reduction for A262922.
On an all-additive odd tail the post-addition values are nonincreasing by
hypothesis, but the increments rise by two. Thus the pre-addition values
decrease by at least two at every pair of steps. This contradiction already
precedes the last constraint on even gcds. It also applies to the sibling
H3, where a shorter argument uses three consecutive additions instead.
-/

open OMA.S_oeis_a262922

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H1_R1_H2_R1.H2 := by
  intro R u N M _ _ hM bound odd _
  have add (k : ℕ) (hk : M ≤ k) :
      sequence R u (2*k+2) = sequence R u (2*k+1) + (2*k+3) + R := by
    rw [recurrence_step262922 R u (2*k+1), if_pos (odd k hk)]
  have descent (j : ℕ) :
      sequence R u (2*(M+j)+1) + 2*j ≤ sequence R u (2*M+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := (bound (2*(M+j)+1) (by omega)).resolve_left
        (fun bad => bad (odd (M+j) (by omega)))
      have a := add (M+j) (by omega)
      have b := add (M+(j+1)) (by omega)
      rw [show 2*(M+j)+1+3 = 2*(M+(j+1))+2 by omega,
        show 2*(M+j)+1+1 = 2*(M+j)+2 by omega] at h
      rw [b,a] at h
      omega
  have := descent (sequence R u (2*M+1)+1)
  omega
