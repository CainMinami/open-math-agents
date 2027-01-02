import OMAStatements.S_oeis_a400823_c2
import Mathlib.Init

open OMA.S_oeis_a400823_c2

private def term (n : Nat) : Int :=
  12*U (n+1) - 2*U n + V (n+2) - 5

private theorem levels (n : Nat) : 2*a (n+3) = term n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => decide
    | m+5 =>
      have h0 := ih m (by omega)
      have h1 := ih (m+1) (by omega)
      have h2 := ih (m+2) (by omega)
      have h3 := ih (m+3) (by omega)
      have h4 := ih (m+4) (by omega)
      have r : a (m+8) = 13*a (m+7) - 44*a (m+6) + 28*a (m+5) + 5*a (m+4) - a (m+3) := by
        rw [show m+8 = (m+2)+6 by omega, a]
      change 2*a (m+8) = term (m+5)
      simp only [term, Nat.add_assoc, Nat.reduceAdd, U, V] at h0 h1 h2 h3 h4 ⊢
      omega

private theorem link (n : Nat) : W (n+1) - W n = 2 * V n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => decide
    | m+2 =>
      have h0 := ih m (by omega)
      have h1 := ih (m+1) (by omega)
      simp only [W,V] at h1 ⊢
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a400823_c2.main := by
  intro n
  refine ⟨levels n, ?_⟩
  induction n with
  | zero => decide
  | succ n ih =>
    have l := levels (n+1)
    have z := link (n+3)
    rw [cumulative]
    simp only [term,Nat.succ_eq_add_one,Nat.add_assoc,Nat.reduceAdd,U] at ih l z ⊢
    omega
