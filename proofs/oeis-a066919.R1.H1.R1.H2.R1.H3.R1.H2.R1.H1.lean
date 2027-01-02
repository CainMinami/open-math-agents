import OMAReductions.R_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Step oeis-a066919.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a066919.R1.H1.R1.H2.R1.H3.R1.H2.R1
-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A066919 (Joseph L. Pe).
-- A direct calculation at k = 1 suffices on this interval. The 28 odd
-- nonsquarefree roots all exit, without the further orbit hypotheses.
-- The preceding interval and the wiki also use multiplicativity:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a066919.R1.H1.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki)

namespace SigmaWindow

open OMA.S_oeis_a066919 (sigma)

private theorem component (p e v : ℕ) (hp : p.Prime)
    (hv : (∑ i ∈ Finset.range (e + 1), p ^ i) = v) :
    sigma (p ^ e) = v := by
  unfold sigma
  rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  exact hv

private theorem combine {x y u v : ℕ} (a : sigma x = u) (b : sigma y = v)
    (h : Nat.Coprime x y) : sigma (x * y) = u * v := by
  rw [← a, ← b]
  simpa only [sigma, ArithmeticFunction.sigma_one_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

private theorem checkSqf {n : ℕ} (hn : n < 625)
    (test : ∀ i : Fin 23, ¬ (i.val+2)*(i.val+2) ∣ n) : Squarefree n := by
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro p hp hd
  have hp2 := hp.two_le
  have small : p < 25 := by
    by_contra! h
    have low := Nat.mul_le_mul h h
    have high := Nat.le_of_dvd (show 0 < n by
      by_contra! hz
      have hh := test ⟨0, by decide⟩
      exact hh (by rw [show n = 0 by omega]; exact dvd_zero _)) hd
    omega
  have z := test ⟨p-2, by omega⟩
  change ¬ (p - 2 + 2)*(p - 2 + 2) ∣ n at z
  rw [Nat.sub_add_cancel hp2] at z
  exact z hd

private theorem gap {x v : ℕ} (t : ℕ) (hv : sigma x = v) (lo : t*t < v)
    (hi : v < (t+1)*(t+1)) : ¬ IsSquare (sigma x) := by
  rw [hv]
  rintro ⟨z, rfl⟩
  rcases le_or_gt z t with h | h
  · exact lo.not_ge (Nat.mul_le_mul h h)
  · exact hi.not_ge (Nat.mul_le_mul h h)

private theorem c3e4 : sigma (3 ^ 4) = 121 :=
  component 3 4 121 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c5e2 : sigma (5 ^ 2) = 31 :=
  component 5 2 31 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c7e2 : sigma (7 ^ 2) = 57 :=
  component 7 2 57 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c5e4 : sigma (5 ^ 4) = 781 :=
  component 5 4 781 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c13e2 : sigma (13 ^ 2) = 183 :=
  component 13 2 183 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c37e2 : sigma (37 ^ 2) = 1407 :=
  component 37 2 1407 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c7e6 : sigma (7 ^ 6) = 137257 :=
  component 7 6 137257 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c3e6 : sigma (3 ^ 6) = 1093 :=
  component 3 6 1093 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c19e4 : sigma (19 ^ 4) = 137561 :=
  component 19 4 137561 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c3e2 : sigma (3 ^ 2) = 13 :=
  component 3 2 13 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c11e4 : sigma (11 ^ 4) = 16105 :=
  component 11 4 16105 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c41e2 : sigma (41 ^ 2) = 1723 :=
  component 41 2 1723 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c5e6 : sigma (5 ^ 6) = 19531 :=
  component 5 6 19531 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c43e2 : sigma (43 ^ 2) = 1893 :=
  component 43 2 1893 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c3e8 : sigma (3 ^ 8) = 9841 :=
  component 3 8 9841 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c47e2 : sigma (47 ^ 2) = 2257 :=
  component 47 2 2257 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c17e2 : sigma (17 ^ 2) = 307 :=
  component 17 2 307 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c7e4 : sigma (7 ^ 4) = 2801 :=
  component 7 4 2801 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c19e2 : sigma (19 ^ 2) = 381 :=
  component 19 2 381 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c53e2 : sigma (53 ^ 2) = 2863 :=
  component 53 2 2863 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c11e2 : sigma (11 ^ 2) = 133 :=
  component 11 2 133 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c13e4 : sigma (13 ^ 4) = 30941 :=
  component 13 4 30941 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c23e4 : sigma (23 ^ 4) = 292561 :=
  component 23 4 292561 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c59e2 : sigma (59 ^ 2) = 3541 :=
  component 59 2 3541 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c61e2 : sigma (61 ^ 2) = 3783 :=
  component 61 2 3783 (by norm_num) (by norm_num [Finset.sum_range_succ])

private theorem c23e2 : sigma (23 ^ 2) = 553 :=
  component 23 2 553 (by norm_num) (by norm_num [Finset.sum_range_succ])

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem interval150 (j : ℕ) (lo : 150 ≤ j) (hi : j < 165)
    (hn : ¬ Squarefree (2*j + 1)) : ¬ IsSquare (sigma ((2*j + 1)^2)) := by
  interval_cases j
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 462 (combine (combine c3e4 c5e2 (by decide)) c7e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 378 (combine c5e4 c13e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem interval165 (j : ℕ) (lo : 165 ≤ j) (hi : j < 180)
    (hn : ¬ Squarefree (2*j + 1)) : ¬ IsSquare (sigma ((2*j + 1)^2)) := by
  interval_cases j
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 412 (combine c3e4 c37e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 370 c7e6 (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 447 (combine c3e6 c13e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem interval180 (j : ℕ) (lo : 180 ≤ j) (hi : j < 195)
    (hn : ¬ Squarefree (2*j + 1)) : ¬ IsSquare (sigma ((2*j + 1)^2)) := by
  interval_cases j
  · have key := gap 370 c19e4 (by decide) (by decide)
    exact key
  · have key := gap 457 (combine c3e2 c11e4 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 456 (combine c3e4 c41e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 503 (combine c3e2 c5e6 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 478 (combine c3e4 c43e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem interval195 (j : ℕ) (lo : 195 ≤ j) (hi : j < 210)
    (hn : ¬ Squarefree (2*j + 1)) : ¬ IsSquare (sigma ((2*j + 1)^2)) := by
  interval_cases j
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 552 (combine c3e8 c5e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem interval210 (j : ℕ) (lo : 210 ≤ j) (hi : j < 225)
    (hn : ¬ Squarefree (2*j + 1)) : ¬ IsSquare (sigma ((2*j + 1)^2)) := by
  interval_cases j
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 522 (combine c3e4 c47e2 (by decide)) (by decide) (by decide)
    exact key
  · have key := gap 489 (combine c5e4 c17e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 582 (combine c3e4 c7e4 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem interval225 (j : ℕ) (lo : 225 ≤ j) (hi : j < 240)
    (hn : ¬ Squarefree (2*j + 1)) : ¬ IsSquare (sigma ((2*j + 1)^2)) := by
  interval_cases j
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 579 (combine c3e6 c17e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 545 (combine c5e4 c19e2 (by decide)) (by decide) (by decide)
    exact key
  · have key := gap 588 (combine c3e4 c53e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem interval240 (j : ℕ) (lo : 240 ≤ j) (hi : j < 255)
    (hn : ¬ Squarefree (2*j + 1)) : ¬ IsSquare (sigma ((2*j + 1)^2)) := by
  interval_cases j
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 706 (combine (combine c3e4 c5e2 (by decide)) c11e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 634 (combine c3e2 c13e4 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem interval255 (j : ℕ) (lo : 255 ≤ j) (hi : j < 270)
    (hn : ¬ Squarefree (2*j + 1)) : ¬ IsSquare (sigma ((2*j + 1)^2)) := by
  interval_cases j
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 645 (combine c3e6 c19e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 760 (combine (combine c3e2 c5e4 (by decide)) c7e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 540 c23e4 (by decide) (by decide)
    exact key
  · have key := gap 654 (combine c3e4 c59e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 610 (combine c7e4 c11e2 (by decide)) (by decide) (by decide)
    exact key

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem interval270 (j : ℕ) (lo : 270 ≤ j) (hi : j < 285)
    (hn : ¬ Squarefree (2*j + 1)) : ¬ IsSquare (sigma ((2*j + 1)^2)) := by
  interval_cases j
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 676 (combine c3e4 c61e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 748 (combine c3e8 c7e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem interval285 (j : ℕ) (lo : 285 ≤ j) (hi : j < 300)
    (hn : ¬ Squarefree (2*j + 1)) : ¬ IsSquare (sigma ((2*j + 1)^2)) := by
  interval_cases j
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 657 (combine c5e4 c23e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · have key := gap 828 (combine (combine c3e4 c5e2 (by decide)) c13e2 (by decide)) (by decide) (by decide)
    exact key
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim
  · exact (hn (checkSqf (by decide) (by decide))).elim

end SigmaWindow

open SigmaWindow

theorem OMA.solution : OMA.R_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro r hl hu ho _ hn _ hs _
  obtain ⟨j, rfl⟩ := ho
  have sq : IsSquare (OMA.S_oeis_a066919.sigma ((2*j + 1)^2)) := hs 1
  by_cases h150 : j < 165
  · exact interval150 j (by omega) h150 hn sq
  by_cases h165 : j < 180
  · exact interval165 j (by omega) h165 hn sq
  by_cases h180 : j < 195
  · exact interval180 j (by omega) h180 hn sq
  by_cases h195 : j < 210
  · exact interval195 j (by omega) h195 hn sq
  by_cases h210 : j < 225
  · exact interval210 j (by omega) h210 hn sq
  by_cases h225 : j < 240
  · exact interval225 j (by omega) h225 hn sq
  by_cases h240 : j < 255
  · exact interval240 j (by omega) h240 hn sq
  by_cases h255 : j < 270
  · exact interval255 j (by omega) h255 hn sq
  by_cases h270 : j < 285
  · exact interval270 j (by omega) h270 hn sq
  exact interval285 j (by omega) (by omega) hn sq
