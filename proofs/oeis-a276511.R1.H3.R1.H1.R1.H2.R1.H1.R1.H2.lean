import OMAReductions.R_oeis_a276511_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a276511

theorem OMA.solution : OMA.R_oeis_a276511_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro i hi
  have h : 3 ≤ catalanMersenne i := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i _ ih =>
      rw [catalanMersenne]
      exact le_trans (show 3 ≤ mersenne 3 by decide)
        (strictMono_mersenne.monotone ih)
  rw [catalanMersenne]
  exact ⟨lucas_lehmer_necessity _ h, lucas_lehmer_sufficiency _ (by omega)⟩
