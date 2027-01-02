import OMAReductions.R_oeis_a087705_R1_H2_R1_H1_R1
import Mathlib

/-! Binary errors before the first multiple of three. -/

theorem OMA.solution : OMA.R_oeis_a087705_R1_H2_R1_H1_R1.H1 := by
  intro n hn h
  let m (i : ℕ) := (fun y : ℕ => 5*y/3)^[i] n
  have hs (i : ℕ) : m (i+1) = 5*m i/3 := Function.iterate_succ_apply' _ _ _
  have hl (i : ℕ) : 2 ≤ m i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [hs]; omega
  let z (i : ℕ) := m i - 1
  let e (i : ℕ) := 3*z (i+1) - 5*z i
  have hb (i : ℕ) : e i ≤ 1 ∧ 3*z (i+1) = 5*z i + e i := by
    have h0 : ¬ 3 ∣ m i := h i
    have h1 := hl i
    unfold e z
    rw [hs]
    omega
  exact ⟨z,e,rfl,fun i => (hb i).1, fun i => (hb i).2⟩
