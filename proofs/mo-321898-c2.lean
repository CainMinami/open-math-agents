import OMAStatements.S_mo_321898_c2
import Mathlib

open OMA.S_mo_321898_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_321898_c2.main := by
  have hlen : ∀ (a : ℕ → Word) (t s : Term), (expand a (.op t s)).length =
      2 * (expand a t).length + (expand a s).length + 1 := by
    intro a t s
    simp only [expand, sh, inv, List.length_append, List.length_map, List.length_reverse,
      List.length_singleton]
    ring
  refine ⟨fun a M hM t => ?_, fun n => ?_⟩
  · induction t with
    | var i => simpa [expand, ldepth, size] using hM i
    | op t s iht ihs =>
      rw [hlen]
      simp only [ldepth, size]
      have h1 : 2 ^ (ldepth t + 1) ≤ 2 ^ max (ldepth t + 1) (ldepth s) :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h2 : 2 ^ ldepth s ≤ 2 ^ max (ldepth t + 1) (ldepth s) :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      set D := 2 ^ max (ldepth t + 1) (ldepth s)
      have e1 : 2 * (2 ^ ldepth t * size t * (M + 1)) ≤ D * size t * (M + 1) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      have e2 : 2 ^ ldepth s * size s * (M + 1) ≤ D * size s * (M + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
      have e3 : D * (size t + size s + 1) * (M + 1) =
          D * size t * (M + 1) + D * size s * (M + 1) + D * (M + 1) := by ring
      rw [e3]
      omega
  · induction n with
    | zero => simp [leftComb, expand, size]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨?_, ?_⟩
      · simp only [leftComb]
        rw [hlen]
        simp only [expand, List.length_singleton, pow_succ]
        omega
      · simp only [leftComb, size]; omega
