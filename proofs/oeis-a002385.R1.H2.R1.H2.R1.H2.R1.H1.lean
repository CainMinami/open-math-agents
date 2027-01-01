import OMAReductions.R_oeis_a002385_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- The digit gap alone is impossible for all 29 ≤ p < 1000.
private lemma closeLengths (p : ℕ) (lo : 29 ≤ p) (hi : p < 1000) :
    (Nat.digits 10 p).length - 2 < (Nat.digits 10 p.primeCounting).length := by
  have a : (Nat.digits 10 p).length ≤ 3 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr hi
  have b : 1 < (Nat.digits 10 p.primeCounting).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) p.primeCounting).mpr
      (le_trans (by decide +kernel : 10^1 ≤ Nat.primeCounting 29)
        (Nat.monotone_primeCounting lo))
  omega

theorem OMA.solution : OMA.R_oeis_a002385_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi _ _ _ _ _ gap
  exact (closeLengths p (by omega) (by omega)).not_ge gap
