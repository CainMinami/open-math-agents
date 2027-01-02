import OMAStatements.S_mo_323072_c2
import Mathlib.Init

open OMA.S_mo_323072_c2

theorem OMA.solution : type_of% @OMA.S_mo_323072_c2.main := by
  intro d hd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hn : 0 < n := by omega
  have step := Nat.pow_le_pow_left (Nat.le_succ n) n
  have lo : n^(n+1) + n^n ≤ (n+1)^(n+1) := by
    rw [Nat.pow_succ, Nat.pow_succ (n+1), ← Nat.mul_succ]
    exact Nat.mul_le_mul_right _ step
  have hi : n^n < (n+1)^(n+1) := by
    have hp := Nat.pow_pos hn (n := n+1)
    omega
  have bounds : n^(n+1) ≤ delta (n+1) ∧ delta (n+1) < 2*(n+1)^(n+1) := by
    unfold delta
    rw [Nat.add_sub_cancel]
    split <;> omega
  refine ⟨bounds.1, bounds.2, ?_⟩
  intro C D i hD hc
  have h : n^(n+1) ≤ C^(n+1) * i^2 :=
    Nat.le_trans bounds.1 (by rw [hD]; exact Nat.mul_le_mul_right _ hc)
  refine ⟨h, ?_⟩
  intro hC
  have lt := Nat.pow_lt_pow_left (show C < n by omega) (show n+1 ≠ 0 by omega)
  apply Nat.lt_of_not_ge
  intro hi
  have hs := Nat.mul_le_mul_left (C^(n+1)) (Nat.pow_le_pow_left hi 2)
  simp at hs
  omega
