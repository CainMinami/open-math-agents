import OMAReductions.R_OeisA261307_conjecture_R2_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @walterreade (parent reduction)
-- Source: https://lefttosolve.com/r/168357#reductions/OeisA261307.conjecture.R2.H2.R1.H1.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7d709b97729f3f5bf60cfbd928182950da53a48d/reductions/OeisA261307.conjecture.R2.H2.R1.H1.R1.H1.R1.lean
-- Source: https://oeis.org/A261307
-- Credit: The Formal Conjectures Authors (statement and sequence)

open OeisA261307

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem intervalZeros :
    (List.range' 113 38).all (fun m => decide (a m = 0 → m = 113)) = true := by
  decide +kernel

-- At q = 797 the largest z with nontrivial gcd with 6383 is 793.
-- Its gcd is 13, and the updated b is already prime.
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_OeisA261307_conjecture_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro m q S k hm hi hz hq _ _ u b d hu hb step _ cap
  exfalso
  have h := List.all_eq_true.mp intervalZeros m (List.mem_range'_1.mpr (by omega))
  have h113 : m = 113 := (of_decide_eq_true h) hz
  have hb0 : b 0 = 6383 := by omega
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨hd, le, dec, hg, hmax⟩ := step 0 hk
  norm_num only [Nat.zero_add] at le dec hg hmax
  rw [hb0] at hg hmax
  have lo : 793 ≤ u 1 + d 0 := by
    by_contra! hs
    exact absurd (hmax 793 hs (by omega)) (by decide)
  have hd0 : d 0 = 13 := by
    have f (z : ℕ) (l : 793 ≤ z) (r : z ≤ 797) :
        1 < Nat.gcd z 6383 → Nat.gcd z 6383 = 13 := by
      interval_cases z <;> decide
    exact hg.trans (f _ lo (by omega) (hg ▸ hd))
  have hb1 : b 1 = 6299 := by omega
  have hk' : 1 < k := by
    by_contra! hsmall
    rw [show k = 1 by omega, hb1] at cap
    omega
  obtain ⟨gt, le', _, hg', _⟩ := step 1 hk'
  have dv : d 1 ∣ 6299 := by rw [hg', ← hb1]; exact Nat.gcd_dvd_right _ _
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 6299)).mp dv with h | h <;> omega
