import OMAStatements.S_oeis_a224342_c2
import Mathlib

-- Upstream: lefttosolve statements/oeis-a224342-c2.lean (declaration OMA.S_oeis_a224342_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof. Build the pair by a simultaneous recursion seeded with a = 1, 2, 4 and b = 1, 2, 3:
-- for j >= 3, a(j) (resp. b(j)) counts the compositions of j + 1 with parts among the earlier
-- values of b (resp. a). `count S n` only depends on S ∩ [1, n], and when 1, 2 ∈ S it grows like
-- the Fibonacci numbers, so a(j), b(j) >= j + 2 for j >= 3; hence the earlier values are exactly
-- the values <= j + 1, and a = transform b, b = transform a. The tables follow by computing the
-- compositions with parts {1, 2, 3, 6} (up to 6) and {1, 2, 4, 7, 13} (up to 16).

namespace W78a224342

open OMA.S_oeis_a224342_c2
open scoped Classical

lemma count_zero (S : Set ℕ) : count S 0 = 1 := by rw [count]

lemma count_succ (S : Set ℕ) (n : ℕ) :
    count S (n + 1) = ∑ i : Fin (n + 1), if i.val + 1 ∈ S then count S (n - i.val) else 0 := by
  rw [count]

lemma count_succ' (S : Set ℕ) (n : ℕ) :
    count S (n + 1) = ∑ i ∈ Finset.range (n + 1), if i + 1 ∈ S then count S (n - i) else 0 := by
  rw [count_succ]
  exact Fin.sum_univ_eq_sum_range (fun i => if i + 1 ∈ S then count S (n - i) else 0) (n + 1)

lemma count_congr : ∀ (n : ℕ) (S T : Set ℕ),
    (∀ m, 1 ≤ m → m ≤ n → (m ∈ S ↔ m ∈ T)) → count S n = count T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S T h
    rcases n with _ | n
    · rw [count_zero, count_zero]
    · rw [count_succ, count_succ]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi := i.isLt
      have hmem : (i.val + 1 ∈ S ↔ i.val + 1 ∈ T) := h _ (by omega) (by omega)
      have hc : count S (n - i.val) = count T (n - i.val) :=
        ih _ (by omega) S T (fun m h1 h2 => h m h1 (by omega))
      by_cases hS : i.val + 1 ∈ S
      · rw [if_pos hS, if_pos (hmem.mp hS), hc]
      · rw [if_neg hS, if_neg (fun hT => hS (hmem.mpr hT))]

lemma count_mono (S : Set ℕ) (h1 : 1 ∈ S) (n : ℕ) : count S n ≤ count S (n + 1) := by
  rw [count_succ, Fin.sum_univ_succ]
  simp [h1]

lemma count_two (S : Set ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ S) (n : ℕ) :
    count S (n + 1) + count S n ≤ count S (n + 2) := by
  rw [count_succ S (n + 1), Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [h1, h2]

lemma count_one (S : Set ℕ) (h1 : 1 ∈ S) : count S 1 = 1 := by
  rw [count_succ]; simp [h1, count_zero]

lemma count_ge (S : Set ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ S) :
    ∀ n, n + 5 ≤ count S (n + 4) ∧ n + 3 ≤ count S (n + 3) := by
  have c0 : count S 0 = 1 := count_zero S
  have c1 : count S 1 = 1 := count_one S h1
  have c2 : count S 1 + count S 0 ≤ count S 2 := count_two S h1 h2 0
  have c3 : count S 2 + count S 1 ≤ count S 3 := count_two S h1 h2 1
  have c4 : count S 3 + count S 2 ≤ count S 4 := count_two S h1 h2 2
  intro n
  induction n with
  | zero => show 5 ≤ count S 4 ∧ 3 ≤ count S 3; omega
  | succ n ih =>
    have h : count S (n + 4) + count S (n + 3) ≤ count S (n + 5) := count_two S h1 h2 (n + 3)
    show n + 6 ≤ count S (n + 5) ∧ n + 4 ≤ count S (n + 4)
    omega

/-- The pair, by simultaneous recursion. -/
noncomputable def P : ℕ → ℕ × ℕ
  | j =>
    if j < 3 then
      (if j = 0 then 1 else if j = 1 then 2 else 4, if j = 0 then 1 else if j = 1 then 2 else 3)
    else
      (count {m | ∃ i, ∃ _ : i < j, (P i).2 = m} (j + 1),
        count {m | ∃ i, ∃ _ : i < j, (P i).1 = m} (j + 1))
termination_by j => j
decreasing_by all_goals (try simp_wf); omega

noncomputable def a (j : ℕ) : ℕ := (P j).1
noncomputable def b (j : ℕ) : ℕ := (P j).2

lemma a0 : a 0 = 1 := by simp only [a]; rw [P]; simp
lemma a1 : a 1 = 2 := by simp only [a]; rw [P]; simp
lemma a2 : a 2 = 4 := by simp only [a]; rw [P]; simp
lemma b0 : b 0 = 1 := by simp only [b]; rw [P]; simp
lemma b1 : b 1 = 2 := by simp only [b]; rw [P]; simp
lemma b2 : b 2 = 3 := by simp only [b]; rw [P]; simp

lemma a_big (j : ℕ) (hj : 3 ≤ j) : a j = count {m | ∃ i, ∃ _ : i < j, b i = m} (j + 1) := by
  simp only [a, b]; rw [P, if_neg (by omega)]

lemma b_big (j : ℕ) (hj : 3 ≤ j) : b j = count {m | ∃ i, ∃ _ : i < j, a i = m} (j + 1) := by
  simp only [a, b]; rw [P, if_neg (by omega)]

lemma a_ge (j : ℕ) (hj : 3 ≤ j) : j + 2 ≤ a j := by
  rw [a_big j hj, show j + 1 = (j - 3) + 4 by omega]
  have m1 : (1 : ℕ) ∈ ({m | ∃ i, ∃ _ : i < j, b i = m} : Set ℕ) := ⟨0, by omega, b0⟩
  have m2 : (2 : ℕ) ∈ ({m | ∃ i, ∃ _ : i < j, b i = m} : Set ℕ) := ⟨1, by omega, b1⟩
  have := (count_ge _ m1 m2 (j - 3)).1
  omega

lemma b_ge (j : ℕ) (hj : 3 ≤ j) : j + 2 ≤ b j := by
  rw [b_big j hj, show j + 1 = (j - 3) + 4 by omega]
  have m1 : (1 : ℕ) ∈ ({m | ∃ i, ∃ _ : i < j, a i = m} : Set ℕ) := ⟨0, by omega, a0⟩
  have m2 : (2 : ℕ) ∈ ({m | ∃ i, ∃ _ : i < j, a i = m} : Set ℕ) := ⟨1, by omega, a1⟩
  have := (count_ge _ m1 m2 (j - 3)).1
  omega

lemma count2 (S : Set ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ S) : count S 2 = 2 := by
  rw [count_succ', Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [h1, h2, count_zero, count_one S h1]

lemma count3 (S : Set ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ S) :
    count S 3 = 3 + (if 3 ∈ S then 1 else 0) := by
  rw [count_succ']
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  by_cases h3 : 3 ∈ S <;> simp [h1, h2, h3, count_zero, count_one S h1, count2 S h1 h2]

lemma transform_b : transform b = a := by
  funext j
  simp only [transform]
  have r1 : 1 ∈ Set.range b := ⟨0, b0⟩
  have r2 : 2 ∈ Set.range b := ⟨1, b1⟩
  have r3 : 3 ∈ Set.range b := ⟨2, b2⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with h | h | h | h
  · subst h; rw [count_one _ r1, a0]
  · subst h; rw [count2 _ r1 r2, a1]
  · subst h; rw [count3 _ r1 r2, if_pos r3, a2]
  · rw [a_big j h]
    refine count_congr _ _ _ (fun m h1 h2 => ?_)
    constructor
    · rintro ⟨i, hi⟩
      by_cases hij : i < j
      · exact ⟨i, hij, hi⟩
      · have := b_ge i (by omega); omega
    · rintro ⟨i, _, hi⟩
      exact ⟨i, hi⟩

lemma transform_a : transform a = b := by
  funext j
  simp only [transform]
  have r1 : 1 ∈ Set.range a := ⟨0, a0⟩
  have r2 : 2 ∈ Set.range a := ⟨1, a1⟩
  have r3 : 3 ∉ Set.range a := by
    rintro ⟨i, hi⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h | h
    · subst h; rw [a0] at hi; omega
    · subst h; rw [a1] at hi; omega
    · subst h; rw [a2] at hi; omega
    · have := a_ge i h; omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with h | h | h | h
  · subst h; rw [count_one _ r1, b0]
  · subst h; rw [count2 _ r1 r2, b1]
  · subst h; rw [count3 _ r1 r2, if_neg r3, b2]
  · rw [b_big j h]
    refine count_congr _ _ _ (fun m h1 h2 => ?_)
    constructor
    · rintro ⟨i, hi⟩
      by_cases hij : i < j
      · exact ⟨i, hij, hi⟩
      · have := a_ge i (by omega); omega
    · rintro ⟨i, _, hi⟩
      exact ⟨i, hi⟩

lemma a_mono : Monotone a := by
  refine monotone_nat_of_le_succ (fun j => ?_)
  rw [← transform_b]
  exact count_mono (Set.range b) ⟨0, b0⟩ (j + 1)

lemma b_mono : Monotone b := by
  refine monotone_nat_of_le_succ (fun j => ?_)
  rw [← transform_a]
  exact count_mono (Set.range a) ⟨0, a0⟩ (j + 1)

/-- Parts {1, 2, 3, 6}. -/
def Tb : Set ℕ := {m | m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6}

lemma memTb (m : ℕ) : m ∈ Tb ↔ (m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6) := Iff.rfl

/-- Parts {1, 2, 4, 7, 13}. -/
def Ta : Set ℕ := {m | m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 7 ∨ m = 13}

lemma memTa (m : ℕ) : m ∈ Ta ↔ (m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 7 ∨ m = 13) := Iff.rfl

lemma vb0 : count Tb 0 = 1 := count_zero _
lemma vb1 : count Tb 1 = 1 := count_one Tb (by simp [memTb])
lemma vb2 : count Tb 2 = 2 := by rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb0, vb1]
lemma vb3 : count Tb 3 = 4 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb0, vb1, vb2]
lemma vb4 : count Tb 4 = 7 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb0, vb1, vb2, vb3]
lemma vb5 : count Tb 5 = 13 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb0, vb1, vb2, vb3, vb4]
lemma vb6 : count Tb 6 = 25 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb0, vb1, vb2, vb3, vb4, vb5]

lemma va0 : count Ta 0 = 1 := count_zero _
lemma va1 : count Ta 1 = 1 := count_one Ta (by simp [memTa])
lemma va2 : count Ta 2 = 2 := by rw [count_succ']; simp [Finset.sum_range_succ, memTa, va0, va1]
lemma va3 : count Ta 3 = 3 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va0, va1, va2]
lemma va4 : count Ta 4 = 6 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va0, va1, va2, va3]
lemma va5 : count Ta 5 = 10 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va0, va1, va2, va3, va4]
lemma va6 : count Ta 6 = 18 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va0, va1, va2, va3, va4, va5]
lemma va7 : count Ta 7 = 32 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va0, va1, va2, va3, va4, va5, va6]
lemma va8 : count Ta 8 = 57 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va0, va1, va2, va3, va4, va5, va6, va7]
lemma va9 : count Ta 9 = 101 := by
  rw [count_succ']
  simp [Finset.sum_range_succ, memTa, va0, va1, va2, va3, va4, va5, va6, va7, va8]
lemma va10 : count Ta 10 = 179 := by
  rw [count_succ']
  simp [Finset.sum_range_succ, memTa, va0, va1, va2, va3, va4, va5, va6, va7, va8, va9]
lemma va11 : count Ta 11 = 318 := by
  rw [count_succ']
  simp [Finset.sum_range_succ, memTa, va0, va1, va2, va3, va4, va5, va6, va7, va8, va9, va10]
lemma va12 : count Ta 12 = 564 := by
  rw [count_succ']
  simp [Finset.sum_range_succ, memTa, va0, va1, va2, va3, va4, va5, va6, va7, va8, va9, va10, va11]
lemma va13 : count Ta 13 = 1002 := by
  rw [count_succ']
  simp [Finset.sum_range_succ, memTa, va0, va1, va2, va3, va4, va5, va6, va7, va8, va9, va10, va11,
    va12]
lemma va14 : count Ta 14 = 1778 := by
  rw [count_succ']
  simp [Finset.sum_range_succ, memTa, va0, va1, va2, va3, va4, va5, va6, va7, va8, va9, va10, va11,
    va12, va13]
lemma va15 : count Ta 15 = 3157 := by
  rw [count_succ']
  simp [Finset.sum_range_succ, memTa, va0, va1, va2, va3, va4, va5, va6, va7, va8, va9, va10, va11,
    va12, va13, va14]
lemma va16 : count Ta 16 = 5603 := by
  rw [count_succ']
  simp [Finset.sum_range_succ, memTa, va0, va1, va2, va3, va4, va5, va6, va7, va8, va9, va10, va11,
    va12, va13, va14, va15]

lemma a3 : a 3 = 7 := by
  rw [← transform_b, transform, ← vb4]
  refine count_congr _ _ _ (fun m h1 h2 => ?_)
  constructor
  · rintro ⟨i, rfl⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h | h
    · subst h; simp [Tb, b0]
    · subst h; simp [Tb, b1]
    · subst h; simp [Tb, b2]
    · have := b_ge i h; omega
  · intro hm
    simp only [Tb, Set.mem_setOf_eq] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨0, b0⟩
    · exact ⟨1, b1⟩
    · exact ⟨2, b2⟩
    · omega

lemma range_a_small (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 5) : (m ∈ Set.range a ↔ m ∈ Ta) := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with h | h | h | h | h
    · subst h; simp [Ta, a0]
    · subst h; simp [Ta, a1]
    · subst h; simp [Ta, a2]
    · subst h; rw [a3] at h2; omega
    · have := a_ge i (by omega); omega
  · intro hm
    simp only [Ta, Set.mem_setOf_eq] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, a0⟩
    · exact ⟨1, a1⟩
    · exact ⟨2, a2⟩
    · omega
    · omega

lemma b3 : b 3 = 6 := by
  rw [← transform_a, transform, ← va4]
  exact count_congr _ _ _ (fun m h1 h2 => range_a_small m h1 (by omega))

lemma b4 : b 4 = 10 := by
  rw [← transform_a, transform, ← va5]
  exact count_congr _ _ _ (fun m h1 h2 => range_a_small m h1 (by omega))

lemma range_b_six (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 6) : (m ∈ Set.range b ↔ m ∈ Tb) := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with h | h | h | h | h
    · subst h; simp [Tb, b0]
    · subst h; simp [Tb, b1]
    · subst h; simp [Tb, b2]
    · subst h; simp [Tb, b3]
    · have := b_mono h; rw [b4] at this; omega
  · intro hm
    simp only [Tb, Set.mem_setOf_eq] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨0, b0⟩
    · exact ⟨1, b1⟩
    · exact ⟨2, b2⟩
    · exact ⟨3, b3⟩

lemma a_tb (i : ℕ) (hi : i ≤ 5) : a i = count Tb (i + 1) := by
  rw [← transform_b, transform]
  exact count_congr _ _ _ (fun m h1 h2 => range_b_six m h1 (by omega))

lemma a4 : a 4 = 13 := by rw [a_tb 4 (by omega), vb5]
lemma a5 : a 5 = 25 := by rw [a_tb 5 (by omega), vb6]

lemma range_a_big (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 16) : (m ∈ Set.range a ↔ m ∈ Ta) := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i by omega) with h | h | h | h | h | h
    · subst h; simp [Ta, a0]
    · subst h; simp [Ta, a1]
    · subst h; simp [Ta, a2]
    · subst h; simp [Ta, a3]
    · subst h; simp [Ta, a4]
    · have := a_mono h; rw [a5] at this; omega
  · intro hm
    simp only [Ta, Set.mem_setOf_eq] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, a0⟩
    · exact ⟨1, a1⟩
    · exact ⟨2, a2⟩
    · exact ⟨3, a3⟩
    · exact ⟨4, a4⟩

lemma b_ta (i : ℕ) (hi : i ≤ 15) : b i = count Ta (i + 1) := by
  rw [← transform_a, transform]
  exact count_congr _ _ _ (fun m h1 h2 => range_a_big m h1 (by omega))

end W78a224342

open W78a224342 in
theorem OMA.solution : type_of% @OMA.S_oeis_a224342_c2.main := by
  refine ⟨a, b, ?_, ?_, transform_a, transform_b⟩
  · intro i
    fin_cases i
    · simp [OMA.S_oeis_a224342_c2.tableA, a0]
    · simp [OMA.S_oeis_a224342_c2.tableA, a1]
    · simp [OMA.S_oeis_a224342_c2.tableA, a2]
    · simp [OMA.S_oeis_a224342_c2.tableA, a3]
    · simp [OMA.S_oeis_a224342_c2.tableA, a4]
    · simp [OMA.S_oeis_a224342_c2.tableA, a5]
  · intro i
    have hi := i.isLt
    rw [b_ta i (by omega)]
    fin_cases i <;> simp [OMA.S_oeis_a224342_c2.tableB, va1, va2, va3, va4, va5, va6, va7, va8,
      va9, va10, va11, va12, va13, va14, va15, va16]
