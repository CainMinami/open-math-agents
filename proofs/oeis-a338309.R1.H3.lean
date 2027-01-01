import OMAReductions.R_oeis_a338309_R1

open Finset
open OMA.S_oeis_a338309

theorem OMA.solution : OMA.R_oeis_a338309_R1.H3 := by
  classical
  intro a ha m s hs
  refine card_le_card_of_injOn (fun i : ℕ+ => a (i + 1))
      (t := (range m).filter Nat.IsSemiprime) ?_ ?_
  · intro i hi
    obtain ⟨hsemi, _, _⟩ := (ha.2 i).1
    exact mem_filter.mpr ⟨mem_range.mpr (hs i hi), hsemi⟩
  · intro i hi j hj heq
    by_contra hne
    have hij : (i : ℕ) ≠ j := by exact_mod_cast hne
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : i + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact ((ha.2 j).1).2.2 (i + 1) hle heq
    · have hle : j + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact ((ha.2 i).1).2.2 (j + 1) hle heq.symm
