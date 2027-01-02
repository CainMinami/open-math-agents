import OMAReductions.R_OeisA237348_conjecture_2_R2_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_OeisA237348_conjecture_2_R2_H1_R1.H2 := by
  intro c x n h
  let idx := fun p => Nat.count Nat.Prime p + 1
  have recover {p : ℕ} (hp : p.Prime) : Nat.nth Nat.Prime (idx p - 1) = p := by
    dsimp [idx]
    exact Nat.nth_count hp
  apply card_le_card_of_injOn idx
  · intro p hp
    obtain ⟨hx, hshift⟩ := mem_filter.mp hp
    obtain ⟨hpx, hpr⟩ := Nat.mem_primesLE.mp hx
    have he : idx p = Nat.primeCounting p := by
      change Nat.count Nat.Prime p + 1 = Nat.count Nat.Prime (p+1)
      rw [Nat.count_succ, if_pos hpr]
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.succ_pos _, ?_⟩, ?_⟩
    · rw [he]
      exact (Nat.monotone_primeCounting hpx).trans_lt h
    · rwa [recover hpr]
  · intro p hp q hq he
    have hpr := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    have hqr := Nat.prime_of_mem_primesLE (mem_filter.mp hq).1
    rw [← recover hpr, he, recover hqr]
