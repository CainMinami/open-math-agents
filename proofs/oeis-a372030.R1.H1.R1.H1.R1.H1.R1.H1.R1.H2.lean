import OMAReductions.R_oeis_a372030_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Step oeis-a372030.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a372030.R1.H1.R1.H1.R1.H1.R1.H1.R1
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

private def pick (k : ℕ) := ([2, 4, 5, 7, 9, 12, 10, 13, 14, 19, 16, 21, 22, 24, 23, 27, 26, 29, 30, 32, 35, 36, 37, 38, 42, 44, 45, 47, 48, 49, 50, 53, 54, 57, 56, 58, 60, 62, 61, 64, 67, 65, 69, 70, 73, 74, 76, 77, 78, 79, 81, 85, 86, 88, 89, 93, 90, 95, 97, 98, 99, 101, 104, 105, 107, 108, 109, 110, 113, 112, 114, 117, 119, 120, 122, 123, 126, 127, 124, 128, 130, 131, 134, 135, 136, 138, 139, 141, 142, 146, 145, 148, 149, 153, 150, 154, 157, 155, 159, 160, 163, 164, 165, 166, 169, 170, 172, 174, 176, 177, 178, 181, 182, 183, 184, 186, 189, 190, 191, 193, 194, 201, 197, 202, 199, 204, 205, 208, 209, 210, 212, 215, 213, 217, 214, 220, 221, 223, 224, 227, 228, 230, 232, 235, 234, 237, 238, 241, 242, 243, 244, 246, 247, 250, 249, 253, 254, 255, 257, 258, 259, 261, 263, 264, 265, 267, 268, 269, 275, 276, 277, 278, 279, 280, 282, 283, 285, 286, 288, 289, 290, 292, 293, 295, 297, 301, 299, 302, 304, 306] : List ℕ).getD k 0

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
private theorem minimal : (List.range 190).all (fun k =>
    valid (prefixTerms k) k (pick k) &&
    decide (excluded k % 2^(pick k) = 2^(pick k)-1)) = true := by
  decide +kernel

private theorem agrees (n : ℕ) (h : n ≤ 190) : terms n = prefixTerms n := by
  induction n with
  | zero => rw [terms, prefixTerms]
  | succ k ih =>
    have e := List.all_eq_true.mp minimal k (List.mem_range.mpr h)
    simp only [Bool.and_eq_true] at e
    rw [terms, ih (by omega), prefixTerms]
    rw [choose_eq _ _ _ e.1 (smaller _ _ (of_decide_eq_true e.2))]
    rfl

private def indexOf (v : ℕ) := ([94, 96, 98, 100, 65, 102, 59, 69, 55, 104, 106, 73, 108, 110, 114, 63, 77, 112, 67, 116, 81, 118, 120, 122, 85, 124, 71, 75, 126, 128, 89, 130, 132, 134, 136, 93, 140, 138, 142, 97, 79, 144, 83, 146, 148, 101, 150, 152, 158, 91, 154, 156, 160, 105, 162, 164, 87, 109, 166, 168, 170, 99, 172, 174, 113, 176, 178, 117, 95, 182, 180, 121, 184, 186, 190] : List ℕ).getD (v-76) 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem occurs : (List.range' 76 75).all (fun v =>
    let n := indexOf v
    decide (0 < n ∧ n ≤ 190 ∧ (prefixTerms n).getD (n-1) 0 = v)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a372030_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro v lo hi _ missing
  have hv : v ∈ List.range' 76 75 :=
    List.mem_range'.mpr ⟨v-76, by omega, by omega⟩
  have e := List.all_eq_true.mp occurs v hv
  simp only [decide_eq_true_eq] at e
  apply False.elim
  apply missing (indexOf v) e.1
  rw [a, agrees _ e.2.1]
  exact e.2.2
