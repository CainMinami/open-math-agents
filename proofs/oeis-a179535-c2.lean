import OMAStatements.S_oeis_a179535_c2
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

open OMA.S_oeis_a179535_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a179535_c2.main := by
  have law : ∀ n, ∃ q, weighted n = n*(5*n+4) + 81*q := by
    intro n
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨q+(10*n+9)*tail n n, ?_⟩
      rw [weighted, hq, a]
      ring
  refine ⟨law, ?_, by decide +kernel⟩
  intro n hn
  obtain ⟨q, hq⟩ := law n
  obtain ⟨d, hd⟩ := hn
  refine ⟨5*n+4 + d*q, ?_⟩
  rw [hq, hd]
  ring
