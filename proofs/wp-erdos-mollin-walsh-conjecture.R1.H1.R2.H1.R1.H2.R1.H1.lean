import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H1_R1_H2_R1
import Mathlib

-- Parts of this file are adapted from the merged proof of wp-erdos-mollin-walsh-conjecture.R1.H1.R2.H1.R1.H1
-- by @para1lel: https://github.com/lefttosolve2/open-math-agents/pull/371181

/-!
Certifies the step for `300 < d ≤ 600`: every squarefree `d ≡ 7 (mod 8)` in this
range has a Pell solution `(X, Y)` with `Y` not divisible by `d`. The table lists
the fundamental solutions; `d ∤ Y` makes the final universal condition vacuous.
-/

open OMA.S_wp_erdos_mollin_walsh_conjecture

private def pellTable : List (ℕ × ℕ × ℕ) :=
  [(303, 2524, 145), (311, 16883880, 957397), (319, 12901780, 722361),
   (327, 217, 12), (335, 604, 33), (359, 360, 19),
   (367, 19019995568, 992835687), (383, 18768, 959), (391, 7338680, 371133),
   (399, 20, 1), (407, 2663, 132), (415, 18412804, 903849),
   (431, 151560720, 7300423), (439, 440, 21), (447, 148, 7),
   (455, 64, 3), (463, 247512720456368, 11502891625161), (471, 7838695, 361188),
   (479, 2989440, 136591), (487, 51906073840568, 2352088722477), (503, 24648, 1099),
   (511, 4188548960, 185290497), (519, 14851876, 651925), (527, 528, 23),
   (535, 1618804, 69987), (543, 669337, 28724), (551, 8380, 357),
   (559, 506568295, 21425556), (583, 8429543, 349116), (591, 165676, 6815),
   (599, 24686379794520, 1008658133851)]

private lemma table_valid :
    pellTable.all (fun t =>
      decide (0 < t.2.2 ∧ t.2.1 ^ 2 = 1 + t.1 * t.2.2 ^ 2 ∧ t.2.2 % t.1 ≠ 0)) = true := by
  decide +kernel

private lemma table_covers :
    (List.range 601).all (fun d =>
      decide (300 < d → d % 8 = 7 → (∀ p ∈ List.range 25, 2 ≤ p → ¬ p * p ∣ d) →
        pellTable.any (fun t => decide (t.1 = d)))) = true := by
  decide +kernel

theorem OMA.solution :
    OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro d h300 h600 hsf hmod _ _
  have hmem_range : d ∈ List.range 601 := List.mem_range.mpr (by omega)
  have hcov := of_decide_eq_true (List.all_eq_true.mp table_covers d hmem_range)
  have hnosq : ∀ p ∈ List.range 25, 2 ≤ p → ¬ p * p ∣ d := by
    intro p _ hp2 hdv
    have hu : IsUnit p := hsf p hdv
    rw [Nat.isUnit_iff] at hu
    omega
  have hany := hcov h300 hmod hnosq
  obtain ⟨t, ht_mem, ht_eq⟩ := List.any_eq_true.mp hany
  have htd : t.1 = d := of_decide_eq_true ht_eq
  have hval := of_decide_eq_true (List.all_eq_true.mp table_valid t ht_mem)
  rw [htd] at hval
  refine ⟨t.2.1, t.2.2, hval.1, hval.2.1, ?_⟩
  intro s z _ hdz _ _
  have hdvd : d * z ∣ t.2.2 := Nat.dvd_of_mem_divisors hdz
  have hdy : d ∣ t.2.2 := dvd_trans (dvd_mul_right d z) hdvd
  exact hval.2.2 (Nat.mod_eq_zero_of_dvd hdy)
