import OMAReductions.R_OeisA243512_conjecture_R1_H2_R1_H1_R1

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A243512/b243512.txt (Charles R. Greathouse IV)
-- Source: https://oeis.org/A243473
-- Adapted from my interval 301 to 600, https://lefttosolve.com/r/218783
-- See also @para1lel on the parent (PR #370291) and @marcusbuffett's R1.
-- All 151 entries in this step are checked, including the two families excluded by the statement.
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

private def table0 : List (List (ℕ × ℕ)) := [
  [],
  [(2,1)],
  [(2,3), (3,1), (5,1)],
  [(2,2)],
  [(3,2)],
  [(2,1), (7,1)],
  [(5,2)],
  [(2,3)],
  [(2,1), (13,1)],
  [(2,1), (3,1), (7,1)],
  [(2,1), (17,1)],
  [(2,2), (5,1)],
  [(11,2)],
  [(3,3)],
  [(13,2)],
  [(2,4)],
  [(2,1), (29,1)],
  [(3,1), (13,1)],
  [(17,2)],
  [(2,4), (3,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 20) : a n ≠ 0 := by
  apply covered 0 table0 (by decide +kernel) n lo
  exact hi

private def table20 : List (List (ℕ × ℕ)) := [
  [(2,1), (37,1)],
  [(2,1), (3,1), (19,1)],
  [(2,1), (41,1)],
  [(2,2), (13,1)],
  [(23,2)],
  [(2,1), (47,1)],
  [(2,3), (5,1), (19,1)],
  [(7,1), (19,1)],
  [(2,1), (53,1)],
  [(2,2), (17,1)],
  [(29,2)],
  [(2,5)],
  [(2,1), (61,1)],
  [(2,1), (3,1), (31,1)],
  [(2,2), (43,1)],
  [(3,1), (31,1)],
  [(2,1), (3,2), (29,1)],
  [(2,1), (5,1), (7,1)],
  [(2,1), (73,1)],
  [(7,1), (31,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval20 (n : ℕ) (lo : 20 ≤ n) (hi : n < 40) : a n ≠ 0 := by
  apply covered 20 table20 (by decide +kernel) n lo
  exact hi

private def table40 : List (List (ℕ × ℕ)) := [
  [(3,4)],
  [(3,2), (7,1)],
  [(2,3), (3,2), (23,1)],
  [(2,1), (5,2)],
  [(2,3), (3,2), (7,1)],
  [(2,1), (3,1), (43,1)],
  [(2,1), (89,1)],
  [(2,2), (29,1)],
  [(47,2)],
  [(3,1), (5,2)],
  [(2,1), (97,1)],
  [(3,1), (7,1), (11,1)],
  [(2,1), (101,1)],
  [(2,4), (5,1)],
  [(53,2)],
  [(2,2), (3,2)],
  [(2,1), (109,1)],
  [(7,3)],
  [(2,1), (113,1)],
  [(2,2), (37,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval40 (n : ℕ) (lo : 40 ≤ n) (hi : n < 60) : a n ≠ 0 := by
  apply covered 40 table40 (by decide +kernel) n lo
  exact hi

private def table60 : List (List (ℕ × ℕ)) := [
  [(59,2)],
  [(2,1), (5,1), (13,1)],
  [(61,2)],
  [(2,6)],
  [(2,2), (83,1)],
  [(2,2), (41,1)],
  [(2,5), (3,3), (5,3)],
  [(2,3), (17,1)],
  [(67,2)],
  [(2,1), (3,1), (67,1)],
  [(2,1), (137,1)],
  [(3,1), (67,1)],
  [(71,2)],
  [(2,1), (7,2)],
  [(73,2)],
  [(2,1), (3,1), (73,1)],
  [(2,1), (149,1)],
  [(2,1), (5,1), (17,1)],
  [(2,9), (3,1), (31,1), (43,1)],
  [(2,6), (3,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval60 (n : ℕ) (lo : 60 ≤ n) (hi : n < 80) : a n ≠ 0 := by
  apply covered 60 table60 (by decide +kernel) n lo
  exact hi

private def table80 : List (List (ℕ × ℕ)) := [
  [(2,1), (157,1)],
  [(3,1), (11,1), (13,1)],
  [(2,2), (5,1), (13,1)],
  [(2,2), (53,1)],
  [(83,2)],
  [(2,1), (167,1)],
  [(2,3), (5,1), (67,1)],
  [(7,1), (79,1)],
  [(2,1), (173,1)],
  [(3,2), (19,1)],
  [(89,2)],
  [(2,1), (179,1)],
  [(2,1), (181,1)],
  [(13,1), (79,1)],
  [(2,3), (3,1), (61,1)],
  [(2,2), (61,1)],
  [(2,4), (3,1), (59,1)],
  [(2,1), (7,1), (17,1)],
  [(2,1), (193,1)],
  [(2,1), (3,1), (97,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval80 (n : ℕ) (lo : 80 ≤ n) (hi : n < 100) : a n ≠ 0 := by
  apply covered 80 table80 (by decide +kernel) n lo
  exact hi

private def table100 : List (List (ℕ × ℕ)) := [
  [(2,1), (197,1)],
  [(2,1), (5,1), (23,1)],
  [(101,2)],
  [(3,2), (5,1), (7,1)],
  [(2,2), (5,1), (17,1)],
  [(2,1), (3,1), (103,1)],
  [(2,2), (139,1)],
  [(2,1), (7,1), (19,1)],
  [(107,2)],
  [(2,5), (5,1)],
  [(109,2)],
  [(3,1), (11,1), (19,1)],
  [(2,3), (3,1), (73,1)],
  [(2,4), (13,1)],
  [(113,2)],
  [(2,1), (227,1)],
  [(2,1), (229,1)],
  [(2,2), (5,2)],
  [(2,1), (233,1)],
  [(3,1), (5,1), (37,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval100 (n : ℕ) (lo : 100 ≤ n) (hi : n < 120) : a n ≠ 0 := by
  apply covered 100 table100 (by decide +kernel) n lo
  exact hi

private def table120 : List (List (ℕ × ℕ)) := [
  [(2,1), (3,2), (101,1)],
  [(3,5)],
  [(2,1), (241,1)],
  [(13,1), (109,1)],
  [(2,2), (163,1)],
  [(11,1), (113,1)],
  [(2,8), (3,1), (7,1), (59,1), (73,1)],
  [(2,7)],
  [(127,2)],
  [(2,1), (3,1), (127,1)],
  [(2,1), (257,1)],
  [(3,3), (7,1)],
  [(131,2)],
  [(2,1), (5,1), (31,1)],
  [(2,3), (151,1)],
  [(7,1), (127,1)],
  [(2,1), (269,1)],
  [(3,2), (31,1)],
  [(137,2)],
  [(2,4), (3,1), (13,1)]]

set_option maxHeartbeats 1600000 in
private theorem interval120 (n : ℕ) (lo : 120 ≤ n) (hi : n < 140) : a n ≠ 0 := by
  apply covered 120 table120 (by decide +kernel) n lo
  exact hi

private def table140 : List (List (ℕ × ℕ)) := [
  [(2,1), (277,1)],
  [(2,1), (3,1), (139,1)],
  [(2,2), (3,1), (5,2)],
  [(2,4), (17,1)],
  [(2,7), (3,2), (5,1), (7,1), (13,1), (43,1)],
  [(7,2), (11,1)],
  [(2,2), (7,2), (139,1)],
  [(3,1), (19,2)],
  [(2,2), (5,3)],
  [(2,2), (97,1)],
  [(149,2)]]

set_option maxHeartbeats 1600000 in
private theorem interval140 (n : ℕ) (lo : 140 ≤ n) (hi : n < 151) : a n ≠ 0 := by
  apply covered 140 table140 (by decide +kernel) n lo
  exact hi

end A243512Interval

open A243512Interval

theorem OMA.solution : OMA.R_OeisA243512_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n hu _ _
  by_cases h0 : n < 20
  · exact interval0 n (by omega) h0
  by_cases h20 : n < 40
  · exact interval20 n (by omega) h20
  by_cases h40 : n < 60
  · exact interval40 n (by omega) h40
  by_cases h60 : n < 80
  · exact interval60 n (by omega) h60
  by_cases h80 : n < 100
  · exact interval80 n (by omega) h80
  by_cases h100 : n < 120
  · exact interval100 n (by omega) h100
  by_cases h120 : n < 140
  · exact interval120 n (by omega) h120
  exact interval140 n (by omega) (by omega)
