import OMAReductions.R_OeisA243512_conjecture_R1_H2_R1_H2_R1

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A243512/b243512.txt (Charles R. Greathouse IV)
-- Source: https://oeis.org/A243473
-- See also @para1lel's lower interval in PR #370291 and @marcusbuffett's R1.
-- All 300 entries are checked, including the two families excluded in H1.
-- The source table supplies candidates only. No minimality claim is needed.

open OeisA243512

namespace A243512Interval

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geom p e + p^(e+1)

private theorem geom_eq (p e : ℕ) :
    geom p e = ∑ j ∈ Finset.range (e+1), p^j := by
  induction e with
  | zero => simp [geom]
  | succ e ih => rw [geom, Finset.sum_range_succ, ih]

private def number : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e)::l => p^e * number l

private def total : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e)::l => geom p e * total l

private def valid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,e)::l =>
      decide p.Prime && decide (Nat.Coprime (p^e) (number l)) && valid l

private theorem value (l : List (ℕ × ℕ)) (h : valid l = true) :
    (∑ d ∈ (number l).divisors, d) = total l := by
  induction l with
  | nil => simp [number, total]
  | cons f l ih =>
    obtain ⟨p,e⟩ := f
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [number, total, Nat.Coprime.sum_divisors_mul h.1.2, ih h.2,
      ← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_one_apply_prime_pow h.1.1, geom_eq]

private def test (n : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  let r := mkRat (total l) (number l)
  valid l && decide (0 < number l) && decide ((r.num - r.den).toNat = n)

-- The least witness is positive because it belongs to the nonempty defining set.
private theorem witnessed (n : ℕ) (l : List (ℕ × ℕ)) (ht : test n l = true) :
    a n ≠ 0 := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ht
  have pos : 0 < number l := ht.1.2
  have e : abundancyDiff (number l) = n := by
    rw [abundancyDiff, if_neg pos.ne', ← Nat.cast_sum, value l ht.1.1]
    exact ht.2
  have h : {i : ℕ | 0 < i ∧ abundancyDiff i = n}.Nonempty :=
    ⟨number l, pos, e⟩
  exact (Nat.sInf_mem h).1.ne'

private def run : ℕ → List (List (ℕ × ℕ)) → Bool
  | _, [] => true
  | b, l::ls => test b l && run (b+1) ls

private theorem covered (b : ℕ) (ls : List (List (ℕ × ℕ))) (h : run b ls = true)
    (n : ℕ) (lo : b ≤ n) (hi : n < b + ls.length) : a n ≠ 0 := by
  induction ls generalizing b with
  | nil => simp only [List.length_nil] at hi; omega
  | cons l ls ih =>
    rw [run, Bool.and_eq_true] at h
    rw [List.length_cons] at hi
    rcases lo.eq_or_lt with he | he
    · subst n
      exact witnessed b l h.1
    · exact ih (b+1) h.2 (by omega) (by omega)

private def table301 : List (List (ℕ × ℕ)) := [
  [(2,1), (5,1), (73,1)],
  [(2,2), (5,1), (53,1)],
  [(19,1), (283,1)],
  [(2,5), (11,1), (263,1)],
  [(3,2), (73,1)],
  [(2,2), (3,2), (5,1), (149,1)],
  [(2,1), (7,1), (59,1)],
  [(2,1), (613,1)],
  [(2,1), (3,1), (307,1)],
  [(2,1), (617,1)],
  [(3,1), (307,1)],
  [(311,2)],
  [(5,2), (47,1)],
  [(2,5), (11,1), (23,1)],
  [(2,1), (3,1), (313,1)],
  [(2,2), (419,1)],
  [(2,1), (7,1), (61,1)],
  [(317,2)],
  [(2,3), (89,1)],
  [(2,2), (17,1), (373,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval301 (n : ℕ) (lo : 301 ≤ n) (hi : n < 321) : a n ≠ 0 := by
  apply covered 301 table301 (by decide +kernel) n lo
  exact hi

private def table321 : List (List (ℕ × ℕ)) := [
  [(2,1), (3,1), (5,2), (7,1)],
  [(2,1), (641,1)],
  [(2,4), (41,1)],
  [(2,7), (3,3), (17,1), (151,1)],
  [(2,1), (647,1)],
  [(2,1), (5,2), (13,1)],
  [(3,1), (977,1)],
  [(2,1), (653,1)],
  [(3,2), (79,1)],
  [(2,4), (7,1), (37,1)],
  [(2,6), (19,1)],
  [(2,1), (661,1)],
  [(2,1), (3,1), (331,1)],
  [(2,2), (443,1)],
  [(3,1), (331,1)],
  [(2,1), (3,4), (269,1)],
  [(2,1), (17,1), (31,1)],
  [(2,1), (673,1)],
  [(2,1), (3,1), (337,1)],
  [(2,1), (677,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval321 (n : ℕ) (lo : 321 ≤ n) (hi : n < 341) : a n ≠ 0 := by
  apply covered 321 table321 (by decide +kernel) n lo
  exact hi

private def table341 : List (List (ℕ × ℕ)) := [
  [(2,1), (5,1), (83,1)],
  [(2,2), (3,2), (13,1), (197,1)],
  [(2,1), (17,2)],
  [(2,1), (3,4), (29,1)],
  [(7,1), (337,1)],
  [(2,2), (5,1), (61,1)],
  [(2,3), (97,1)],
  [(347,2)],
  [(2,1), (13,1), (41,1)],
  [(349,2)],
  [(2,1), (3,1), (349,1)],
  [(2,1), (701,1)],
  [(2,2), (233,1)],
  [(353,2)],
  [(2,1), (3,1), (353,1)],
  [(2,1), (709,1)],
  [(2,1), (3,2), (5,1), (43,1)],
  [(2,2), (13,1), (29,1)],
  [(5,1), (353,1)],
  [(359,2)]]

set_option maxHeartbeats 1600000 in
private theorem interval341 (n : ℕ) (lo : 341 ≤ n) (hi : n < 361) : a n ≠ 0 := by
  apply covered 341 table341 (by decide +kernel) n lo
  exact hi

private def table361 : List (List (ℕ × ℕ)) := [
  [(2,3), (101,1)],
  [(2,4), (3,1), (227,1)],
  [(3,1), (31,2)],
  [(3,6)],
  [(2,2), (241,1)],
  [(2,8), (3,1), (5,2), (29,1), (31,1)],
  [(2,1), (7,1), (71,1)],
  [(2,1), (733,1)],
  [(2,1), (3,1), (367,1)],
  [(2,2), (491,1)],
  [(3,1), (367,1)],
  [(2,1), (3,2), (317,1)],
  [(3,1), (7,1), (31,1)],
  [(373,2)],
  [(2,1), (3,1), (373,1)],
  [(2,2), (5,2), (11,1)],
  [(2,1), (7,1), (73,1)],
  [(2,4), (199,1), (397,1)],
  [(3,1), (13,1), (19,1)],
  [(2,1), (757,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval361 (n : ℕ) (lo : 361 ≤ n) (hi : n < 381) : a n ≠ 0 := by
  apply covered 361 table361 (by decide +kernel) n lo
  exact hi

private def table381 : List (List (ℕ × ℕ)) := [
  [(2,2), (13,1), (31,1)],
  [(2,1), (761,1)],
  [(3,1), (379,1)],
  [(383,2)],
  [(2,1), (3,1), (383,1)],
  [(2,1), (769,1)],
  [(7,1), (379,1)],
  [(2,1), (773,1)],
  [(2,3), (3,4)],
  [(389,2)],
  [(2,4), (5,1), (13,1)],
  [(2,1), (5,2), (89,1)],
  [(2,4), (3,1), (7,2)],
  [(2,2), (3,5)],
  [(2,2), (3,1), (97,1)],
  [(2,6), (3,1), (239,1)],
  [(2,1), (5,1), (97,1)],
  [(2,3), (3,2), (11,1), (17,1)],
  [(2,1), (3,1), (397,1)],
  [(2,1), (797,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval381 (n : ℕ) (lo : 381 ≤ n) (hi : n < 401) : a n ≠ 0 := by
  apply covered 381 table381 (by decide +kernel) n lo
  exact hi

private def table401 : List (List (ℕ × ℕ)) := [
  [(3,4), (7,1)],
  [(401,2)],
  [(2,3), (113,1)],
  [(2,4), (3,1), (5,1), (37,1)],
  [(7,1), (397,1)],
  [(2,1), (809,1)],
  [(2,2), (269,1)],
  [(2,6), (3,1), (19,1), (227,1)],
  [(2,4), (107,1)],
  [(409,2)],
  [(2,1), (3,1), (409,1)],
  [(2,1), (5,2), (17,1)],
  [(2,4), (53,1)],
  [(2,1), (3,2), (353,1)],
  [(2,1), (827,1)],
  [(2,1), (829,1)],
  [(3,1), (5,2), (23,1)],
  [(2,3), (3,1), (277,1)],
  [(2,2), (277,1)],
  [(419,2)]]

set_option maxHeartbeats 1600000 in
private theorem interval401 (n : ℕ) (lo : 401 ≤ n) (hi : n < 421) : a n ≠ 0 := by
  apply covered 401 table401 (by decide +kernel) n lo
  exact hi

private def table421 : List (List (ℕ × ℕ)) := [
  [(2,1), (19,2)],
  [(2,6), (3,3), (71,1)],
  [(2,1), (3,1), (421,1)],
  [(2,2), (563,1)],
  [(3,2), (103,1)],
  [(2,4), (7,1), (349,1)],
  [(2,1), (3,3), (37,1)],
  [(2,1), (853,1)],
  [(7,1), (421,1)],
  [(2,1), (857,1)],
  [(2,1), (11,1), (59,1)],
  [(2,4), (7,3)],
  [(3,2), (5,1), (37,1)],
  [(2,3), (3,4), (5,1), (19,1)],
  [(2,1), (3,1), (433,1)],
  [(2,4), (463,1)],
  [(2,1), (5,1), (107,1)],
  [(2,5), (3,3), (227,1)],
  [(3,1), (7,1), (37,1)],
  [(2,1), (877,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval421 (n : ℕ) (lo : 421 ≤ n) (hi : n < 441) : a n ≠ 0 := by
  apply covered 421 table421 (by decide +kernel) n lo
  exact hi

private def table441 : List (List (ℕ × ℕ)) := [
  [(2,1), (3,1), (439,1)],
  [(2,1), (881,1)],
  [(3,3), (31,1)],
  [(443,2)],
  [(2,1), (11,1), (61,1)],
  [(2,4), (17,1), (23,1)],
  [(2,2), (11,2)],
  [(2,3), (11,1), (37,1)],
  [(3,2), (109,1)],
  [(2,2), (13,1), (37,1)],
  [(5,1), (7,1), (31,1)],
  [(2,2), (17,1), (29,1)],
  [(13,1), (439,1)],
  [(2,1), (3,2), (7,2), (41,1)],
  [(2,1), (907,1)],
  [(2,1), (3,2), (389,1)],
  [(2,1), (7,1), (89,1)],
  [(2,2), (11,2), (43,1)],
  [(3,1), (5,1), (11,2)],
  [(2,5), (5,1), (7,1), (269,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval441 (n : ℕ) (lo : 441 ≤ n) (hi : n < 461) : a n ≠ 0 := by
  apply covered 441 table441 (by decide +kernel) n lo
  exact hi

private def table461 : List (List (ℕ × ℕ)) := [
  [(2,1), (5,1), (113,1)],
  [(461,2)],
  [(2,3), (7,2)],
  [(2,5), (5,1), (7,1), (53,1)],
  [(2,1), (3,1), (463,1)],
  [(2,1), (929,1)],
  [(3,1), (5,2), (7,1)],
  [(467,2)],
  [(2,1), (3,1), (5,2), (11,1)],
  [(2,1), (937,1)],
  [(7,1), (463,1)],
  [(2,1), (941,1)],
  [(2,6), (13,1)],
  [(2,3), (3,2), (11,1), (241,1)],
  [(2,1), (947,1)],
  [(2,3), (5,1), (379,1)],
  [(3,1), (1427,1)],
  [(2,1), (953,1)],
  [(2,1), (5,1), (7,1), (11,1)],
  [(479,2)]]

set_option maxHeartbeats 1600000 in
private theorem interval461 (n : ℕ) (lo : 461 ≤ n) (hi : n < 481) : a n ≠ 0 := by
  apply covered 461 table461 (by decide +kernel) n lo
  exact hi

private def table481 : List (List (ℕ × ℕ)) := [
  [(2,5), (29,1)],
  [(2,4), (5,1), (71,1)],
  [(19,1), (463,1)],
  [(2,2), (643,1)],
  [(2,1), (967,1)],
  [(2,6), (13,1), (31,1)],
  [(2,1), (7,2), (11,1)],
  [(2,5), (3,1), (13,1), (19,1)],
  [(2,1), (3,1), (487,1)],
  [(2,1), (977,1)],
  [(3,1), (487,1)],
  [(491,2)],
  [(2,1), (13,1), (59,1)],
  [(2,3), (11,1), (41,1)],
  [(7,1), (487,1)],
  [(2,1), (3,4), (13,1)],
  [(2,4), (5,1), (17,1)],
  [(2,9), (3,1), (31,1), (283,1)],
  [(3,2), (5,1), (43,1)],
  [(2,1), (997,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval481 (n : ℕ) (lo : 481 ≤ n) (hi : n < 501) : a n ≠ 0 := by
  apply covered 481 table481 (by decide +kernel) n lo
  exact hi

private def table501 : List (List (ℕ × ℕ)) := [
  [(2,1), (3,1), (499,1)],
  [(2,4), (5,1), (17,1), (67,1)],
  [(3,1), (499,1)],
  [(503,2)],
  [(3,1), (7,1), (43,1)],
  [(2,1), (1009,1)],
  [(7,1), (499,1)],
  [(2,1), (1013,1)],
  [(2,2), (337,1)],
  [(509,2)],
  [(2,9)],
  [(2,1), (1021,1)],
  [(3,1), (7,1), (137,1)],
  [(2,2), (683,1)],
  [(2,2), (3,1), (127,1)],
  [(2,9), (3,2), (5,1), (31,1), (199,1)],
  [(2,1), (5,1), (127,1)],
  [(2,1), (1033,1)],
  [(2,2), (13,1), (43,1)],
  [(2,2), (691,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval501 (n : ℕ) (lo : 501 ≤ n) (hi : n < 521) : a n ≠ 0 := by
  apply covered 501 table501 (by decide +kernel) n lo
  exact hi

private def table521 : List (List (ℕ × ℕ)) := [
  [(3,3), (37,1)],
  [(3,2), (7,2), (13,2)],
  [(2,2), (3,4)],
  [(523,2)],
  [(2,1), (3,1), (523,1)],
  [(2,1), (1049,1)],
  [(2,2), (349,1)],
  [(2,2), (3,1), (19,2)],
  [(2,3), (149,1)],
  [(2,2), (3,2), (13,1), (101,1)],
  [(2,2), (19,1), (31,1)],
  [(2,1), (1061,1)],
  [(2,1), (5,1), (131,1)],
  [(2,4), (7,1), (61,1)],
  [(2,5), (67,1)],
  [(2,1), (1069,1)],
  [(2,2), (3,1), (401,1)],
  [(2,1), (3,2), (13,2), (29,1)],
  [(3,2), (401,1)],
  [(2,1), (3,2), (461,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval521 (n : ℕ) (lo : 521 ≤ n) (hi : n < 541) : a n ≠ 0 := by
  apply covered 521 table521 (by decide +kernel) n lo
  exact hi

private def table541 : List (List (ℕ × ℕ)) := [
  [(2,1), (5,2), (23,1)],
  [(5,2), (7,2)],
  [(2,1), (3,1), (5,2), (13,1)],
  [(2,2), (5,1), (97,1)],
  [(3,1), (541,1)],
  [(2,8), (3,1), (7,1), (43,1), (257,1)],
  [(2,1), (7,1), (107,1)],
  [(2,1), (1093,1)],
  [(2,1), (3,1), (547,1)],
  [(2,1), (1097,1)],
  [(3,1), (547,1)],
  [(2,4), (3,1), (347,1)],
  [(2,1), (1103,1)],
  [(2,3), (631,1)],
  [(7,1), (547,1)],
  [(2,1), (1109,1)],
  [(2,3), (157,1)],
  [(557,2)],
  [(2,5), (3,4)],
  [(2,1), (1117,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval541 (n : ℕ) (lo : 541 ≤ n) (hi : n < 561) : a n ≠ 0 := by
  apply covered 541 table541 (by decide +kernel) n lo
  exact hi

private def table561 : List (List (ℕ × ℕ)) := [
  [(2,4), (5,2)],
  [(2,3), (3,1), (373,1)],
  [(2,4), (73,1)],
  [(563,2)],
  [(2,2), (13,1), (47,1)],
  [(2,2), (5,1), (101,1)],
  [(3,1), (1697,1)],
  [(2,2), (3,1), (11,2)],
  [(3,2), (139,1)],
  [(569,2)],
  [(3,1), (7,3)],
  [(2,4), (3,1), (5,1), (53,1)],
  [(2,1), (3,1), (571,1)],
  [(2,3), (19,1), (29,1)],
  [(3,1), (571,1)],
  [(2,5), (3,3), (5,1), (229,1)],
  [(2,1), (7,1), (113,1)],
  [(2,1), (1153,1)],
  [(2,1), (3,1), (577,1)],
  [(2,2), (3,4), (5,1), (89,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval561 (n : ℕ) (lo : 561 ≤ n) (hi : n < 581) : a n ≠ 0 := by
  apply covered 561 table561 (by decide +kernel) n lo
  exact hi

private def table581 : List (List (ℕ × ℕ)) := [
  [(3,1), (577,1)],
  [(2,2), (3,4), (5,1), (53,1)],
  [(3,1), (13,1), (31,1)],
  [(2,4), (5,1), (439,1)],
  [(7,1), (577,1)],
  [(2,3), (3,1), (389,1)],
  [(2,2), (389,1)],
  [(587,2)],
  [(2,1), (13,1), (71,1)],
  [(2,5), (607,1)],
  [(3,1), (13,1), (101,1)],
  [(2,1), (5,1), (11,2)],
  [(11,1), (13,1), (17,1)],
  [(593,2)],
  [(2,1), (23,1), (43,1)],
  [(2,3), (13,1), (43,1)],
  [(3,1), (1787,1)],
  [(2,1), (1193,1)],
  [(2,6), (17,1)],
  [(599,2)]]

set_option maxHeartbeats 1600000 in
private theorem interval581 (n : ℕ) (lo : 581 ≤ n) (hi : n < 601) : a n ≠ 0 := by
  apply covered 581 table581 (by decide +kernel) n lo
  exact hi

end A243512Interval

open A243512Interval

theorem OMA.solution : OMA.R_OeisA243512_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu _ _
  by_cases h301 : n < 321
  · exact interval301 n (by omega) h301
  by_cases h321 : n < 341
  · exact interval321 n (by omega) h321
  by_cases h341 : n < 361
  · exact interval341 n (by omega) h341
  by_cases h361 : n < 381
  · exact interval361 n (by omega) h361
  by_cases h381 : n < 401
  · exact interval381 n (by omega) h381
  by_cases h401 : n < 421
  · exact interval401 n (by omega) h401
  by_cases h421 : n < 441
  · exact interval421 n (by omega) h421
  by_cases h441 : n < 461
  · exact interval441 n (by omega) h441
  by_cases h461 : n < 481
  · exact interval461 n (by omega) h461
  by_cases h481 : n < 501
  · exact interval481 n (by omega) h481
  by_cases h501 : n < 521
  · exact interval501 n (by omega) h501
  by_cases h521 : n < 541
  · exact interval521 n (by omega) h521
  by_cases h541 : n < 561
  · exact interval541 n (by omega) h541
  by_cases h561 : n < 581
  · exact interval561 n (by omega) h561
  exact interval581 n (by omega) (by omega)
