import OMAReductions.R_oeis_a372030_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Step oeis-a372030.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a372030.R1.H1.R1.H1.R1.H1.R1.H1.R1
-- Credit: @damred


open OMA.S_oeis_a372030

-- Verify both admissibility and minimality before using a proposed even term.
private def valid (l : List ℕ) (k m : ℕ) : Bool :=
  let t := m + l.getD k 0
  decide (0 < m) && !(l.contains m) && decide (0 < t) &&
    !(l.contains t) && (t != m)

private theorem choose_eq (l : List ℕ) (k m : ℕ) (yes : valid l k m = true)
    (no : (List.range m).all (fun i => !(valid l k i)) = true) :
    choose l (k+1) = m := by
  let S : Set ℕ := {i | 0 < i ∧ i ∉ l ∧ 0 < op i (l.getD k 0) ∧
    op i (l.getD k 0) ∉ l ∧ op i (l.getD k 0) ≠ i}
  have iffValid (i : ℕ) : valid l k i = true ↔ i ∈ S := by
    simp [valid, S, op, and_assoc]
  change sInf S = m
  have hm := (iffValid m).mp yes
  apply Nat.le_antisymm (Nat.sInf_le hm)
  apply Nat.le_of_not_gt
  intro lt
  have h := List.all_eq_true.mp no _ (List.mem_range.mpr lt)
  rw [(iffValid _).mpr (Nat.sInf_mem ⟨m, hm⟩)] at h
  contradiction

private def pick (k : ℕ) := ([2, 4, 5, 7, 9, 12, 10, 13, 14, 19, 16, 21, 22, 24, 23, 27, 26, 29, 30, 32, 35, 36, 37, 38, 42, 44, 45, 47, 48, 49, 50, 53, 54, 57, 56, 58, 60, 62, 61, 64, 67, 65, 69, 70, 73, 74, 76, 77, 78, 79, 81, 85, 86, 88, 89, 93, 90, 95, 97, 98, 99, 101, 104, 105, 107, 108, 109, 110, 113, 112, 114, 117, 119, 120, 122, 123, 126, 127, 124, 128, 130, 131, 134, 135, 136, 138, 139, 141, 142, 146, 145, 148] : List ℕ).getD k 0

private def prefixTerms : ℕ → List ℕ
  | 0 => [1]
  | k+1 =>
    let l := prefixTerms k
    l ++ [pick k, pick k + l.getD k 0]

-- Each bit of seen records membership in the corresponding prefix.
private def seen : ℕ → ℕ
  | 0 => 2^1
  | k+1 => seen k ||| 2^(pick k) ||| 2^(pick k + (prefixTerms k).getD k 0)

private theorem seen_iff (k i : ℕ) :
    (seen k).testBit i = true ↔ i ∈ prefixTerms k := by
  induction k with
  | zero => rw [seen, prefixTerms, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton, eq_comm]
  | succ k ih =>
    rw [seen, prefixTerms]
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    simp only [or_assoc, eq_comm]

-- A positive i is excluded if either i or its forced partner already occurs.
private def excluded (k : ℕ) :=
  seen k ||| (seen k >>> (prefixTerms k).getD k 0) ||| 2^0

private theorem smaller (k m : ℕ) (h : excluded k % 2^m = 2^m-1) :
    (List.range m).all (fun i => !(valid (prefixTerms k) k i)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have lt := List.mem_range.mp hi
  have e := congrArg (fun x : ℕ => x.testBit i) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, lt,
    decide_true, Bool.true_and, excluded, Nat.testBit_or, Bool.or_eq_true,
    Nat.testBit_shiftRight, seen_iff, Nat.testBit_two_pow, decide_eq_true_eq] at e
  rcases e with (ha | hb) | hc
  · simp [valid, ha]
  · rw [Nat.add_comm] at hb
    simp only [valid, List.contains_iff_mem.mpr hb, Bool.not_true, Bool.and_false, Bool.false_and, Bool.not_false]
  · subst i
    simp [valid]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem minimal : (List.range 92).all (fun k =>
    valid (prefixTerms k) k (pick k) &&
    decide (excluded k % 2^(pick k) = 2^(pick k)-1)) = true := by
  decide +kernel

private theorem agrees (n : ℕ) (h : n ≤ 92) : terms n = prefixTerms n := by
  induction n with
  | zero => rw [terms, prefixTerms]
  | succ k ih =>
    have e := List.all_eq_true.mp minimal k (List.mem_range.mpr h)
    simp only [Bool.and_eq_true] at e
    rw [terms, ih (by omega), prefixTerms]
    rw [choose_eq _ _ _ e.1 (smaller _ _ (of_decide_eq_true e.2))]
    rfl

private def indexOf (v : ℕ) := ([1, 2, 3, 4, 6, 5, 8, 7, 10, 14, 9, 12, 16, 18, 11, 22, 13, 15, 20, 17, 24, 26, 30, 28, 19, 34, 32, 21, 36, 38, 23, 40, 25, 29, 42, 44, 46, 48, 27, 33, 31, 50, 37, 52, 54, 35, 56, 58, 60, 62, 41, 45, 64, 66, 39, 70, 68, 72, 49, 74, 78, 76, 43, 80, 84, 53, 82, 47, 86, 88, 57, 61, 90, 92, 51] : List ℕ).getD (v-1) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem occurs : (List.range' 1 75).all (fun v =>
    let n := indexOf v
    decide (0 < n ∧ n ≤ 92 ∧ (prefixTerms n).getD (n-1) 0 = v)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a372030_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro v lo hi _ missing
  have hv : v ∈ List.range' 1 75 :=
    List.mem_range'.mpr ⟨v-1, by omega, by omega⟩
  have e := List.all_eq_true.mp occurs v hv
  simp only [decide_eq_true_eq] at e
  apply False.elim
  apply missing (indexOf v) e.1
  rw [a, agrees _ e.2.1]
  exact e.2.2
