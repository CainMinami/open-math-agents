import OMAReductions.R_OeisA243512_conjecture_R1_H2_R1_H1_R1_H2_R1

-- Credit: @thatoneguy006
-- Adapted from the merged proof of the n ≤ 150 interval.
-- Source: abundancy witnesses computed from σ(i)/i in lowest terms.
-- No minimality claim is needed.

open OeisA243512

namespace A243512Upper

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

private def table151 : List (List (ℕ × ℕ)) := [
  [(2, 3), (41, 1)],
  [(2, 4), (3, 1), (5, 1), (13, 1)],
  [(2, 1), (3, 1), (151, 1)],
  [(2, 3), (3, 1), (101, 1)],
  [(2, 2), (101, 1)],
  [(5, 4)],
  [(2, 1), (11, 2)],
  [(2, 1), (313, 1)],
  [(2, 1), (3, 1), (157, 1)],
  [(2, 1), (317, 1)]]

set_option maxHeartbeats 0 in
private theorem interval151 (n : ℕ) (lo : 151 ≤ n) (hi : n < 161) : a n ≠ 0 := by
  apply covered 151 table151 (by decide +kernel) n lo
  exact hi

private def table161 : List (List (ℕ × ℕ)) := [
  [(3, 2), (37, 1)],
  [(2, 1), (3, 2), (137, 1)],
  [(2, 5), (19, 1)],
  [(2, 4), (5, 1), (23, 1)],
  [(2, 1), (3, 1), (163, 1)],
  [(2, 3), (3, 1), (109, 1)],
  [(2, 1), (7, 1), (31, 1)],
  [(167, 2)],
  [(3, 1), (11, 2)],
  [(2, 1), (337, 1)]]

set_option maxHeartbeats 0 in
private theorem interval161 (n : ℕ) (lo : 161 ≤ n) (hi : n < 171) : a n ≠ 0 := by
  apply covered 161 table161 (by decide +kernel) n lo
  exact hi

private def table171 : List (List (ℕ × ℕ)) := [
  [(3, 1), (11, 1), (31, 1)],
  [(2, 2), (227, 1)],
  [(2, 1), (5, 1), (41, 1)],
  [(173, 2)],
  [(2, 1), (347, 1)],
  [(2, 1), (349, 1)],
  [(2, 2), (3, 1), (131, 1)],
  [(3, 2), (5, 2)],
  [(2, 1), (11, 1), (23, 1)],
  [(179, 2)]]

set_option maxHeartbeats 0 in
private theorem interval171 (n : ℕ) (lo : 171 ≤ n) (hi : n < 181) : a n ≠ 0 := by
  apply covered 171 table171 (by decide +kernel) n lo
  exact hi

private def table181 : List (List (ℕ × ℕ)) := [
  [(2, 1), (5, 1), (43, 1)],
  [(181, 2)],
  [(3, 1), (7, 1), (47, 1)],
  [(2, 2), (3, 2), (5, 1), (89, 1)],
  [(3, 2), (43, 1)],
  [(2, 5), (3, 3), (5, 1), (73, 1)],
  [(2, 1), (3, 1), (5, 3)],
  [(2, 1), (373, 1)],
  [(3, 1), (563, 1)],
  [(2, 2), (251, 1)]]

set_option maxHeartbeats 0 in
private theorem interval181 (n : ℕ) (lo : 181 ≤ n) (hi : n < 191) : a n ≠ 0 := by
  apply covered 181 table181 (by decide +kernel) n lo
  exact hi

private def table191 : List (List (ℕ × ℕ)) := [
  [(5, 1), (7, 1), (11, 1)],
  [(191, 2)],
  [(2, 3), (53, 1)],
  [(2, 4), (3, 1), (5, 1), (17, 1)],
  [(2, 1), (3, 1), (193, 1)],
  [(2, 1), (389, 1)],
  [(2, 1), (5, 2), (7, 1)],
  [(197, 2)],
  [(5, 1), (193, 1)],
  [(2, 1), (397, 1)]]

set_option maxHeartbeats 0 in
private theorem interval191 (n : ℕ) (lo : 191 ≤ n) (hi : n < 201) : a n ≠ 0 := by
  apply covered 191 table191 (by decide +kernel) n lo
  exact hi

private def table201 : List (List (ℕ × ℕ)) := [
  [(2, 1), (3, 1), (199, 1)],
  [(2, 1), (401, 1)],
  [(3, 1), (199, 1)],
  [(2, 1), (3, 2), (173, 1)],
  [(2, 1), (13, 1), (23, 1)],
  [(2, 1), (409, 1)],
  [(7, 1), (199, 1)],
  [(2, 3), (3, 1), (137, 1)],
  [(3, 3), (13, 1)],
  [(2, 4), (3, 1), (131, 1)]]

set_option maxHeartbeats 0 in
private theorem interval201 (n : ℕ) (lo : 201 ≤ n) (hi : n < 211) : a n ≠ 0 := by
  apply covered 201 table201 (by decide +kernel) n lo
  exact hi

private def table211 : List (List (ℕ × ℕ)) := [
  [(2, 1), (13, 2)],
  [(2, 1), (421, 1)],
  [(2, 1), (3, 1), (211, 1)],
  [(2, 2), (5, 1), (37, 1)],
  [(3, 1), (211, 1)],
  [(2, 3), (3, 2), (11, 1), (109, 1)],
  [(2, 1), (17, 1), (19, 1)],
  [(2, 1), (433, 1)],
  [(7, 1), (211, 1)],
  [(2, 2), (13, 1), (17, 1)]]

set_option maxHeartbeats 0 in
private theorem interval211 (n : ℕ) (lo : 211 ≤ n) (hi : n < 221) : a n ≠ 0 := by
  apply covered 211 table211 (by decide +kernel) n lo
  exact hi

private def table221 : List (List (ℕ × ℕ)) := [
  [(2, 6), (5, 1)],
  [(2, 4), (7, 1), (181, 1)],
  [(2, 1), (443, 1)],
  [(223, 2)],
  [(2, 1), (3, 1), (223, 1)],
  [(2, 1), (449, 1)],
  [(2, 2), (149, 1)],
  [(227, 2)],
  [(2, 1), (3, 1), (5, 1), (31, 1)],
  [(2, 1), (457, 1)]]

set_option maxHeartbeats 0 in
private theorem interval221 (n : ℕ) (lo : 221 ≤ n) (hi : n < 231) : a n ≠ 0 := by
  apply covered 221 table221 (by decide +kernel) n lo
  exact hi

private def table231 : List (List (ℕ × ℕ)) := [
  [(2, 1), (3, 1), (229, 1)],
  [(2, 1), (461, 1)],
  [(2, 5), (13, 1)],
  [(233, 2)],
  [(2, 1), (11, 1), (31, 1)],
  [(2, 2), (5, 1), (41, 1)],
  [(7, 1), (229, 1)],
  [(2, 3), (3, 1), (157, 1)],
  [(2, 2), (157, 1)],
  [(239, 2)]]

set_option maxHeartbeats 0 in
private theorem interval231 (n : ℕ) (lo : 231 ≤ n) (hi : n < 241) : a n ≠ 0 := by
  apply covered 231 table231 (by decide +kernel) n lo
  exact hi

private def table241 : List (List (ℕ × ℕ)) := [
  [(3, 1), (7, 1), (19, 1)],
  [(241, 2)],
  [(2, 2), (13, 1), (19, 1)],
  [(2, 3), (3, 2), (5, 1), (107, 1)],
  [(3, 1), (241, 1)],
  [(2, 5), (3, 3), (5, 1), (97, 1)],
  [(2, 1), (7, 1), (47, 1)],
  [(2, 5), (3, 1), (151, 1)],
  [(3, 1), (19, 1), (29, 1)],
  [(2, 2), (331, 1)]]

set_option maxHeartbeats 0 in
private theorem interval241 (n : ℕ) (lo : 241 ≤ n) (hi : n < 251) : a n ≠ 0 := by
  apply covered 241 table241 (by decide +kernel) n lo
  exact hi

private def table251 : List (List (ℕ × ℕ)) := [
  [(2, 2), (3, 1), (61, 1)],
  [(251, 2)],
  [(2, 1), (3, 2), (5, 2)],
  [(2, 2), (5, 1), (229, 1)],
  [(2, 8)],
  [(2, 1), (509, 1)],
  [(3, 2), (61, 1)],
  [(2, 2), (3, 1), (13, 2)],
  [(2, 4), (3, 2)],
  [(2, 3), (5, 1), (13, 1), (181, 1)]]

set_option maxHeartbeats 0 in
private theorem interval251 (n : ℕ) (lo : 251 ≤ n) (hi : n < 261) : a n ≠ 0 := by
  apply covered 251 table251 (by decide +kernel) n lo
  exact hi

private def table261 : List (List (ℕ × ℕ)) := [
  [(2, 1), (3, 2), (5, 1), (31, 1)],
  [(2, 1), (521, 1)],
  [(2, 3), (73, 1)],
  [(263, 2)],
  [(2, 1), (3, 1), (263, 1)],
  [(2, 3), (5, 1), (211, 1)],
  [(3, 1), (797, 1)],
  [(2, 1), (5, 1), (7, 2)],
  [(5, 1), (7, 1), (17, 1)],
  [(269, 2)]]

set_option maxHeartbeats 0 in
private theorem interval261 (n : ℕ) (lo : 261 ≤ n) (hi : n < 271) : a n ≠ 0 := by
  apply covered 261 table261 (by decide +kernel) n lo
  exact hi

private def table271 : List (List (ℕ × ℕ)) := [
  [(2, 1), (3, 1), (5, 1), (37, 1)],
  [(2, 1), (541, 1)],
  [(2, 1), (3, 1), (271, 1)],
  [(2, 3), (311, 1)],
  [(2, 2), (181, 1)],
  [(2, 2), (3, 2), (179, 1)],
  [(2, 1), (5, 1), (67, 1)],
  [(2, 3), (13, 1), (19, 1)],
  [(2, 1), (3, 1), (277, 1)],
  [(2, 1), (557, 1)]]

set_option maxHeartbeats 0 in
private theorem interval271 (n : ℕ) (lo : 271 ≤ n) (hi : n < 281) : a n ≠ 0 := by
  apply covered 271 table271 (by decide +kernel) n lo
  exact hi

private def table281 : List (List (ℕ × ℕ)) := [
  [(3, 2), (67, 1)],
  [(281, 2)],
  [(2, 1), (5, 2), (11, 1)],
  [(2, 2), (3, 2), (19, 1)],
  [(2, 1), (3, 1), (283, 1)],
  [(2, 1), (569, 1)],
  [(3, 3), (19, 1)],
  [(2, 3), (3, 2), (167, 1)],
  [(5, 2), (43, 1)],
  [(2, 1), (577, 1)]]

set_option maxHeartbeats 0 in
private theorem interval281 (n : ℕ) (lo : 281 ≤ n) (hi : n < 291) : a n ≠ 0 := by
  apply covered 281 table281 (by decide +kernel) n lo
  exact hi

private def table291 : List (List (ℕ × ℕ)) := [
  [(7, 1), (283, 1)],
  [(2, 3), (3, 1), (193, 1)],
  [(2, 4), (37, 1)],
  [(293, 2)],
  [(2, 5), (17, 1)],
  [(2, 5), (7, 2), (31, 1)],
  [(3, 1), (887, 1)],
  [(2, 1), (593, 1)],
  [(2, 2), (197, 1)],
  [(2, 2), (13, 1), (337, 1)]]

set_option maxHeartbeats 0 in
private theorem interval291 (n : ℕ) (lo : 291 ≤ n) (hi : n < 301) : a n ≠ 0 := by
  apply covered 291 table291 (by decide +kernel) n lo
  exact hi

end A243512Upper

open A243512Upper

theorem OMA.solution : OMA.R_OeisA243512_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _ _ _
  by_cases h151 : n < 161
  · exact interval151 n (by omega) h151
  by_cases h161 : n < 171
  · exact interval161 n (by omega) h161
  by_cases h171 : n < 181
  · exact interval171 n (by omega) h171
  by_cases h181 : n < 191
  · exact interval181 n (by omega) h181
  by_cases h191 : n < 201
  · exact interval191 n (by omega) h191
  by_cases h201 : n < 211
  · exact interval201 n (by omega) h201
  by_cases h211 : n < 221
  · exact interval211 n (by omega) h211
  by_cases h221 : n < 231
  · exact interval221 n (by omega) h221
  by_cases h231 : n < 241
  · exact interval231 n (by omega) h231
  by_cases h241 : n < 251
  · exact interval241 n (by omega) h241
  by_cases h251 : n < 261
  · exact interval251 n (by omega) h251
  by_cases h261 : n < 271
  · exact interval261 n (by omega) h261
  by_cases h271 : n < 281
  · exact interval271 n (by omega) h271
  by_cases h281 : n < 291
  · exact interval281 n (by omega) h281
  exact interval291 n (by omega) (by omega)
