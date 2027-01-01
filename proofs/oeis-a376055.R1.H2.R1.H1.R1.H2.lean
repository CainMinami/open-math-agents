import OMAReductions.R_oeis_a376055_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a376055_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a376055_R1_H2_R1_H1_R1.H2
  intro update seed D d0 recD replay M n valid
  induction n with
  | zero =>
    change seed % M ≡ D 0 [MOD M]
    rw [d0]
    exact Nat.mod_modEq _ _
  | succ n ih =>
    let c := 2*n+33
    let z := replay M n
    let u := c-z.2%c
    let m := z.1/(u/Nat.gcd u (2*z.2))
    have h : z.2 ≡ D n [MOD z.1] := ih (fun j hj => valid j (by omega))
    obtain ⟨hc,hu⟩ := valid n (by omega)
    have e : z.2 % c = D n % c := h.of_dvd hc
    have p : 0 < u := Nat.sub_pos_of_lt (Nat.mod_lt _ (by unfold c; omega))
    have upd : z.2 + z.2^2/u ≡ D n + (D n)^2/u [MOD m] := (update _ _ _ _ p hu h).2
    change (z.2 + z.2^2/u)%m ≡ D (n+1) [MOD m]
    have eq : D (n+1) = D n + (D n)^2/u := by
      unfold u
      rw [e]
      exact recD _
    rw [eq]
    exact (Nat.mod_modEq _ _).trans upd

