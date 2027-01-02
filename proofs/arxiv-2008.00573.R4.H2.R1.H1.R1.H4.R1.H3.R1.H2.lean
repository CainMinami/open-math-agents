import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H3_R1

/-!
# Two leaves and degree bounds of seven

Use the two sum equations and counts of degrees from one to seven.
For each pair of marks the arithmetic lemma exhibits one of a list
of sufficient supplies. Each supply gives an explicit spherical
insertion. For example, with marks two and three, a leaf and four
fours in the first remainder and three fives in the second suffice.
All insertions keep both joining labels of degree at least two.

Uses the ancestor insertion theorem and reader of gp4 and gp11,
based on xa1's marked formulation.
-/
namespace LeafBox
open Finset OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.ExtendedGlue

theorem stock {K I : Multiset ℕ} {a n : ℕ} (h : K ≤ I)
    (u : n ≤ I.count a) (v : K.count a < n) : a ::ₘ K ≤ I := by
  apply Multiset.le_iff_count.mpr
  intro b
  rw [Multiset.count_cons]
  have := Multiset.le_iff_count.mp h b
  by_cases e : b = a
  · subst b
    simp
    omega
  · simpa [e,Ne.symm e] using this

theorem pay {K I : Multiset ℕ} {z a x : ℕ}
    (h : z ::ₘ K ≤ I) (u : a + 2 ≤ z) (v : x ≠ 0) :
    K ≤ I ∧ (if x = 0 then a+2 ≤ x else x=x ∧ ∃ i ∈ I-K, a+2 ≤ i) := by
  have l := Multiset.le_iff_count.mp h z
  simp at l
  rw [if_neg v]
  refine ⟨?_,rfl,z,Multiset.count_pos.mp ?_,u⟩
  · apply Multiset.le_iff_count.mpr
    intro b
    have p := Multiset.le_iff_count.mp h b
    rw [Multiset.count_cons] at p
    omega
  · rw [Multiset.count_sub]
    omega

theorem tally {I : Multiset ℕ} (p : ∀ i ∈ I, 1 ≤ i) (h : ∀ i ∈ I, i ≤ 7) :
    I.card = I.count 1 + I.count 2 + I.count 3 + I.count 4 + I.count 5 + I.count 6 + I.count 7 ∧
    I.sum = 1*I.count 1 + 2*I.count 2 + 3*I.count 3 + 4*I.count 4 +
      5*I.count 5 + 6*I.count 6 + 7*I.count 7 := by
  induction I using Multiset.induction_on with
  | empty => simp
  | @cons a I ih =>
    have l := p a (Multiset.mem_cons_self _ _)
    have r := h a (Multiset.mem_cons_self _ _)
    obtain ⟨c,s⟩ := ih (fun i e => p i (Multiset.mem_cons_of_mem e))
      (fun i e => h i (Multiset.mem_cons_of_mem e))
    rw [Multiset.card_cons,Multiset.sum_cons,c,s]
    interval_cases a <;> simp <;> omega

theorem largeCount {x : ℕ} {I : Multiset ℕ}
    (u : x ≤ 3) (h : ∀ i ∈ x ::ₘ I, i ≤ 7) (m : ∃ i ∈ x ::ₘ I, 4 ≤ i) :
    1 ≤ I.count 4 + I.count 5 + I.count 6 + I.count 7 := by
  obtain ⟨i,hi,l⟩ := m
  have r := h i hi
  have c := Multiset.count_pos.mpr ((Multiset.mem_cons.mp hi).resolve_left (by omega))
  interval_cases i <;> omega

set_option maxHeartbeats 12000000 in
theorem arithmeticCD (i1 i2 i3 i4 i5 i6 i7 j1 j2 j3 j4 j5 j6 j7 : ℕ)
    (sx : 2 + (1*i1 + 2*i2 + 3*i3 + 4*i4 + 5*i5 + 6*i6 + 7*i7) =
      2*((i1 + i2 + i3 + i4 + i5 + i6 + i7) + (j1 + j2 + j3 + j4 + j5 + j6 + j7) + 2))
    (sy : 3 + (1*j1 + 2*j2 + 3*j3 + 4*j4 + 5*j5 + 6*j6 + 7*j7) = 2 + (1*i1 + 2*i2 + 3*i3 + 4*i4 + 5*i5 + 6*i6 + 7*i7))
    (one : 1 ≤ i1) (two : 1 ≤ j1)
    (mx : 1 ≤ i4+i5+i6+i7) (my : 1 ≤ j4+j5+j6+j7)
    (Q : Prop)
    (hit0 : 1 ≤ i1 → 4 ≤ i4 → 3 ≤ j5 → Q)
    (hit1 : 2 ≤ i5 → 1 ≤ j1 → 2 ≤ j5 → Q)
    (hit2 : 2 ≤ i5 → 1 ≤ j1 → 2 ≤ j4 → Q)
    (hit3 : 2 ≤ i5 → 1 ≤ j1 → 1 ≤ j7 → Q)
    (hit4 : 2 ≤ i5 → 1 ≤ j1 → 1 ≤ j6 → Q)
    (hit5 : 2 ≤ i4 → 1 ≤ j1 → 1 ≤ j7 → Q)
    (hit6 : 2 ≤ i4 → 1 ≤ j1 → 1 ≤ j6 → Q)
    (hit7 : 1 ≤ i3 → 1 ≤ i5 → 1 ≤ j1 → 1 ≤ j7 → Q)
    (hit8 : 1 ≤ i1 → 1 ≤ i3 → 1 ≤ i4 → 1 ≤ j7 → Q)
    (hit9 : 1 ≤ i7 → 1 ≤ j1 → 1 ≤ j7 → Q)
    (hit10 : 1 ≤ i7 → 1 ≤ j1 → 1 ≤ j6 → Q)
    (hit11 : 1 ≤ i7 → 1 ≤ j1 → 1 ≤ j5 → Q)
    (hit12 : 1 ≤ i7 → 1 ≤ j1 → 1 ≤ j4 → Q)
    (hit13 : 1 ≤ i6 → 1 ≤ j1 → 1 ≤ j7 → Q)
    (hit14 : 1 ≤ i6 → 1 ≤ j1 → 1 ≤ j6 → Q)
    (hit15 : 1 ≤ i6 → 1 ≤ j1 → 1 ≤ j5 → Q)
    (hit16 : 1 ≤ i6 → 1 ≤ j1 → 1 ≤ j4 → Q)
    : Q := by
  have cut0 : 4 + 5*i1 + 4*i2 + 3*i3 + 2*i4 + 1*i5 + 4*j1 + 2*j2 ≤ 1*i7 + 2*j4 + 4*j5 + 6*j6 + 8*j7 := by linarith only [sx,sy]
  have cut1 : 5 + 4*i1 + 2*i2 + 5*j1 + 4*j2 + 3*j3 + 2*j4 + 1*j5 ≤ 2*i4 + 4*i5 + 6*i6 + 8*i7 + 1*j7 := by linarith only [sx,sy]
  have cut2 : 3 + 3*i1 + 2*i2 + 1*i3 + 3*j1 + 2*j2 + 1*j3 ≤ 1*i5 + 2*i6 + 3*i7 + 1*j5 + 2*j6 + 3*j7 := by linarith only [sx,sy]
  have cut3 : 12 + 9*i1 + 4*i2 + 12*j1 + 10*j2 + 8*j3 + 6*j4 + 4*j5 + 2*j6 ≤ 1*i3 + 6*i4 + 11*i5 + 16*i6 + 21*i7 := by linarith only [sx,sy]
  clear sx sy
  by_cases gi6_1 : 1 ≤ i6
  · by_cases gj4_1 : 1 ≤ j4
    · exact hit16 gi6_1 two gj4_1
    by_cases gj5_1 : 1 ≤ j5
    · exact hit15 gi6_1 two gj5_1
    by_cases gj6_1 : 1 ≤ j6
    · exact hit14 gi6_1 two gj6_1
    exact hit13 gi6_1 two (by clear cut0 cut1 cut2 cut3 mx; omega)
  by_cases gi7_1 : 1 ≤ i7
  · by_cases gj4_1 : 1 ≤ j4
    · exact hit12 gi7_1 two gj4_1
    by_cases gj5_1 : 1 ≤ j5
    · exact hit11 gi7_1 two gj5_1
    by_cases gj6_1 : 1 ≤ j6
    · exact hit10 gi7_1 two gj6_1
    exact hit9 gi7_1 two (by clear cut0 cut1 cut2 cut3 mx; omega)
  by_cases gi4_2 : 2 ≤ i4
  · by_cases gj6_1 : 1 ≤ j6
    · exact hit6 gi4_2 two gj6_1
    by_cases gj7_1 : 1 ≤ j7
    · exact hit5 gi4_2 two gj7_1
    by_cases gi5_2 : 2 ≤ i5
    · by_cases gj4_2 : 2 ≤ j4
      · exact hit2 gi5_2 two gj4_2
      exact hit1 gi5_2 two (by clear cut1 cut2 cut3 mx my; omega)
    exact hit0 one (by clear cut0 cut2 cut3 mx my; omega) (by clear cut0 cut1 cut3 mx my; omega)
  by_cases gi5_2 : 2 ≤ i5
  · by_cases gj6_1 : 1 ≤ j6
    · exact hit4 gi5_2 two gj6_1
    by_cases gj7_1 : 1 ≤ j7
    · exact hit3 gi5_2 two gj7_1
    by_cases gj4_2 : 2 ≤ j4
    · exact hit2 gi5_2 two gj4_2
    exact hit1 gi5_2 two (by clear cut1 cut2 cut3 mx my; omega)
  by_cases gi4_1 : 1 ≤ i4
  · exact hit8 one (by clear cut0 cut1 cut2 mx my; omega) gi4_1 (by clear cut0 cut2 cut3 mx my; omega)
  exact hit7 (by clear cut0 cut1 cut2 mx my; omega) (by clear cut0 cut1 cut2 cut3 my; omega) two (by clear cut0 cut2 cut3 mx my; omega)

set_option maxHeartbeats 12000000 in
theorem arithmeticCE (i1 i2 i3 i4 i5 i6 i7 j1 j2 j3 j4 j5 j6 j7 : ℕ)
    (sx : 2 + (1*i1 + 2*i2 + 3*i3 + 4*i4 + 5*i5 + 6*i6 + 7*i7) =
      2*((i1 + i2 + i3 + i4 + i5 + i6 + i7) + (j1 + j2 + j3 + j4 + j5 + j6 + j7) + 2))
    (sy : 4 + (1*j1 + 2*j2 + 3*j3 + 4*j4 + 5*j5 + 6*j6 + 7*j7) = 2 + (1*i1 + 2*i2 + 3*i3 + 4*i4 + 5*i5 + 6*i6 + 7*i7))
    (one : 1 ≤ i1) (two : 1 ≤ j1)
    (mx : 1 ≤ i4+i5+i6+i7)
    (Q : Prop)
    (hit0 : 2 ≤ i4 → 1 ≤ j1 → 1 ≤ j7 → Q)
    (hit1 : 2 ≤ i4 → 1 ≤ j1 → 1 ≤ j6 → Q)
    (hit2 : 2 ≤ i4 → 1 ≤ j1 → 1 ≤ j5 → Q)
    (hit3 : 1 ≤ i1 → 1 ≤ i3 → 1 ≤ i4 → 1 ≤ j7 → Q)
    (hit4 : 1 ≤ i7 → 1 ≤ j1 → 1 ≤ j3 → Q)
    (hit5 : 1 ≤ i1 → 1 ≤ i7 → 1 ≤ j7 → Q)
    (hit6 : 1 ≤ i1 → 1 ≤ i7 → 1 ≤ j6 → Q)
    (hit7 : 1 ≤ i1 → 1 ≤ i7 → 1 ≤ j5 → Q)
    (hit8 : 1 ≤ i1 → 1 ≤ i7 → 1 ≤ j4 → Q)
    (hit9 : 1 ≤ i1 → 1 ≤ i6 → 1 ≤ j7 → Q)
    (hit10 : 1 ≤ i1 → 1 ≤ i6 → 1 ≤ j6 → Q)
    (hit11 : 1 ≤ i1 → 1 ≤ i6 → 1 ≤ j5 → Q)
    (hit12 : 1 ≤ i1 → 1 ≤ i6 → 1 ≤ j4 → Q)
    (hit13 : 1 ≤ i1 → 1 ≤ i5 → 1 ≤ j7 → Q)
    (hit14 : 1 ≤ i1 → 1 ≤ i5 → 1 ≤ j6 → Q)
    (hit15 : 1 ≤ i1 → 1 ≤ i5 → 1 ≤ j5 → Q)
    (hit16 : 1 ≤ i1 → 1 ≤ i5 → 1 ≤ j4 → Q)
    : Q := by
  have cut0 : 2 + 5*i1 + 4*i2 + 3*i3 + 2*i4 + 1*i5 + 4*j1 + 2*j2 ≤ 1*i7 + 2*j4 + 4*j5 + 6*j6 + 8*j7 := by linarith only [sx,sy]
  have cut1 : 4 + 12*i1 + 10*i2 + 8*i3 + 6*i4 + 4*i5 + 2*i6 + 9*j1 + 4*j2 ≤ 1*j3 + 6*j4 + 11*j5 + 16*j6 + 21*j7 := by linarith only [sx,sy]
  have cut2 : 4 + 4*i1 + 2*i2 + 5*j1 + 4*j2 + 3*j3 + 2*j4 + 1*j5 ≤ 2*i4 + 4*i5 + 6*i6 + 8*i7 + 1*j7 := by linarith only [sx,sy]
  have cut3 : 2 + 3*i1 + 2*i2 + 1*i3 + 3*j1 + 2*j2 + 1*j3 ≤ 1*i5 + 2*i6 + 3*i7 + 1*j5 + 2*j6 + 3*j7 := by linarith only [sx,sy]
  have cut4 : 10 + 9*i1 + 4*i2 + 12*j1 + 10*j2 + 8*j3 + 6*j4 + 4*j5 + 2*j6 ≤ 1*i3 + 6*i4 + 11*i5 + 16*i6 + 21*i7 := by linarith only [sx,sy]
  clear sx sy
  by_cases gi5_1 : 1 ≤ i5
  · by_cases gj4_1 : 1 ≤ j4
    · exact hit16 one gi5_1 gj4_1
    by_cases gj5_1 : 1 ≤ j5
    · exact hit15 one gi5_1 gj5_1
    by_cases gj6_1 : 1 ≤ j6
    · exact hit14 one gi5_1 gj6_1
    by_cases gj7_1 : 1 ≤ j7
    · exact hit13 one gi5_1 gj7_1
    exact hit4 (by clear cut1 cut2 cut3 cut4 mx; omega) two (by clear cut0 cut2 cut3 cut4 mx; omega)
  by_cases gi6_1 : 1 ≤ i6
  · by_cases gj4_1 : 1 ≤ j4
    · exact hit12 one gi6_1 gj4_1
    by_cases gj5_1 : 1 ≤ j5
    · exact hit11 one gi6_1 gj5_1
    by_cases gj6_1 : 1 ≤ j6
    · exact hit10 one gi6_1 gj6_1
    by_cases gj7_1 : 1 ≤ j7
    · exact hit9 one gi6_1 gj7_1
    exact hit4 (by clear cut1 cut2 cut3 cut4 mx; omega) two (by clear cut0 cut2 cut3 cut4 mx; omega)
  by_cases gi7_1 : 1 ≤ i7
  · by_cases gj3_1 : 1 ≤ j3
    · exact hit4 gi7_1 two gj3_1
    by_cases gj4_1 : 1 ≤ j4
    · exact hit8 one gi7_1 gj4_1
    by_cases gj5_1 : 1 ≤ j5
    · exact hit7 one gi7_1 gj5_1
    by_cases gj6_1 : 1 ≤ j6
    · exact hit6 one gi7_1 gj6_1
    exact hit5 one gi7_1 (by clear cut0 cut2 cut3 cut4 mx; omega)
  by_cases gi3_1 : 1 ≤ i3
  · by_cases gj7_1 : 1 ≤ j7
    · exact hit3 one gi3_1 (by clear cut0 cut1 cut2 cut3 cut4; omega) gj7_1
    by_cases gj5_1 : 1 ≤ j5
    · exact hit2 (by clear cut0 cut1 cut3 cut4 mx; omega) two gj5_1
    exact hit1 (by clear cut0 cut1 cut3 cut4 mx; omega) two (by clear cut0 cut1 cut2 cut4 mx; omega)
  by_cases gj5_1 : 1 ≤ j5
  · exact hit2 (by clear cut0 cut1 cut2 cut3 mx; omega) two gj5_1
  by_cases gj6_1 : 1 ≤ j6
  · exact hit1 (by clear cut0 cut1 cut2 cut3 mx; omega) two gj6_1
  exact hit0 (by clear cut0 cut1 cut2 cut3 mx; omega) two (by clear cut0 cut1 cut2 cut4 mx; omega)

set_option maxHeartbeats 12000000 in
theorem arithmeticCF (i1 i2 i3 i4 i5 i6 i7 j1 j2 j3 j4 j5 j6 j7 : ℕ)
    (sx : 2 + (1*i1 + 2*i2 + 3*i3 + 4*i4 + 5*i5 + 6*i6 + 7*i7) =
      2*((i1 + i2 + i3 + i4 + i5 + i6 + i7) + (j1 + j2 + j3 + j4 + j5 + j6 + j7) + 2))
    (sy : 5 + (1*j1 + 2*j2 + 3*j3 + 4*j4 + 5*j5 + 6*j6 + 7*j7) = 2 + (1*i1 + 2*i2 + 3*i3 + 4*i4 + 5*i5 + 6*i6 + 7*i7))
    (one : 1 ≤ i1) (two : 1 ≤ j1)
    (mx : 1 ≤ i4+i5+i6+i7)
    (Q : Prop)
    (hit0 : 1 ≤ i1 → 2 ≤ i4 → 1 ≤ j7 → Q)
    (hit1 : 1 ≤ i1 → 2 ≤ i4 → 1 ≤ j6 → Q)
    (hit2 : 1 ≤ i1 → 2 ≤ i4 → 1 ≤ j5 → Q)
    (hit3 : 1 ≤ i1 → 1 ≤ i3 → 1 ≤ i4 → 1 ≤ j7 → Q)
    (hit4 : 1 ≤ i7 → 1 ≤ j1 → 1 ≤ j3 → Q)
    (hit5 : 1 ≤ i1 → 1 ≤ i7 → 1 ≤ j7 → Q)
    (hit6 : 1 ≤ i1 → 1 ≤ i7 → 1 ≤ j6 → Q)
    (hit7 : 1 ≤ i1 → 1 ≤ i7 → 1 ≤ j5 → Q)
    (hit8 : 1 ≤ i1 → 1 ≤ i7 → 1 ≤ j4 → Q)
    (hit9 : 1 ≤ i1 → 1 ≤ i6 → 1 ≤ j7 → Q)
    (hit10 : 1 ≤ i1 → 1 ≤ i6 → 1 ≤ j6 → Q)
    (hit11 : 1 ≤ i1 → 1 ≤ i6 → 1 ≤ j5 → Q)
    (hit12 : 1 ≤ i1 → 1 ≤ i6 → 1 ≤ j4 → Q)
    (hit13 : 1 ≤ i1 → 1 ≤ i5 → 1 ≤ j7 → Q)
    (hit14 : 1 ≤ i1 → 1 ≤ i5 → 1 ≤ j6 → Q)
    (hit15 : 1 ≤ i1 → 1 ≤ i5 → 1 ≤ j5 → Q)
    (hit16 : 1 ≤ i1 → 1 ≤ i5 → 1 ≤ j4 → Q)
    : Q := by
  have cut0 : 5*i1 + 4*i2 + 3*i3 + 2*i4 + 1*i5 + 4*j1 + 2*j2 ≤ 1*i7 + 2*j4 + 4*j5 + 6*j6 + 8*j7 := by linarith only [sx,sy]
  have cut1 : 12*i1 + 10*i2 + 8*i3 + 6*i4 + 4*i5 + 2*i6 + 9*j1 + 4*j2 ≤ 1 + 1*j3 + 6*j4 + 11*j5 + 16*j6 + 21*j7 := by linarith only [sx,sy]
  have cut2 : 3 + 4*i1 + 2*i2 + 5*j1 + 4*j2 + 3*j3 + 2*j4 + 1*j5 ≤ 2*i4 + 4*i5 + 6*i6 + 8*i7 + 1*j7 := by linarith only [sx,sy]
  have cut3 : 1 + 3*i1 + 2*i2 + 1*i3 + 3*j1 + 2*j2 + 1*j3 ≤ 1*i5 + 2*i6 + 3*i7 + 1*j5 + 2*j6 + 3*j7 := by linarith only [sx,sy]
  have cut4 : 8 + 9*i1 + 4*i2 + 12*j1 + 10*j2 + 8*j3 + 6*j4 + 4*j5 + 2*j6 ≤ 1*i3 + 6*i4 + 11*i5 + 16*i6 + 21*i7 := by linarith only [sx,sy]
  clear sx sy
  by_cases gi5_1 : 1 ≤ i5
  · by_cases gj4_1 : 1 ≤ j4
    · exact hit16 one gi5_1 gj4_1
    by_cases gj5_1 : 1 ≤ j5
    · exact hit15 one gi5_1 gj5_1
    by_cases gj6_1 : 1 ≤ j6
    · exact hit14 one gi5_1 gj6_1
    by_cases gj7_1 : 1 ≤ j7
    · exact hit13 one gi5_1 gj7_1
    exact hit4 (by clear cut1 cut2 cut3 cut4 mx; omega) two (by clear cut0 cut2 cut3 cut4 mx; omega)
  by_cases gi6_1 : 1 ≤ i6
  · by_cases gj4_1 : 1 ≤ j4
    · exact hit12 one gi6_1 gj4_1
    by_cases gj5_1 : 1 ≤ j5
    · exact hit11 one gi6_1 gj5_1
    by_cases gj6_1 : 1 ≤ j6
    · exact hit10 one gi6_1 gj6_1
    by_cases gj7_1 : 1 ≤ j7
    · exact hit9 one gi6_1 gj7_1
    exact hit4 (by clear cut1 cut2 cut3 cut4 mx; omega) two (by clear cut0 cut2 cut3 cut4 mx; omega)
  by_cases gi7_1 : 1 ≤ i7
  · by_cases gj3_1 : 1 ≤ j3
    · exact hit4 gi7_1 two gj3_1
    by_cases gj4_1 : 1 ≤ j4
    · exact hit8 one gi7_1 gj4_1
    by_cases gj5_1 : 1 ≤ j5
    · exact hit7 one gi7_1 gj5_1
    by_cases gj6_1 : 1 ≤ j6
    · exact hit6 one gi7_1 gj6_1
    exact hit5 one gi7_1 (by clear cut0 cut2 cut3 cut4 mx; omega)
  by_cases gi3_1 : 1 ≤ i3
  · by_cases gj7_1 : 1 ≤ j7
    · exact hit3 one gi3_1 (by clear cut0 cut1 cut2 cut3 cut4; omega) gj7_1
    by_cases gj5_1 : 1 ≤ j5
    · exact hit2 one (by clear cut0 cut1 cut3 cut4 mx; omega) gj5_1
    exact hit1 one (by clear cut0 cut1 cut3 cut4 mx; omega) (by clear cut0 cut1 cut2 cut4 mx; omega)
  by_cases gj5_1 : 1 ≤ j5
  · exact hit2 one (by clear cut0 cut1 cut2 cut3 mx; omega) gj5_1
  by_cases gj6_1 : 1 ≤ j6
  · exact hit1 one (by clear cut0 cut1 cut2 cut3 mx; omega) gj6_1
  exact hit0 one (by clear cut0 cut1 cut2 cut3 mx; omega) (by clear cut0 cut1 cut2 cut4 mx; omega)

set_option maxHeartbeats 12000000 in
theorem arithmeticDD (i1 i2 i3 i4 i5 i6 i7 j1 j2 j3 j4 j5 j6 j7 : ℕ)
    (sx : 3 + (1*i1 + 2*i2 + 3*i3 + 4*i4 + 5*i5 + 6*i6 + 7*i7) =
      2*((i1 + i2 + i3 + i4 + i5 + i6 + i7) + (j1 + j2 + j3 + j4 + j5 + j6 + j7) + 2))
    (sy : 3 + (1*j1 + 2*j2 + 3*j3 + 4*j4 + 5*j5 + 6*j6 + 7*j7) = 3 + (1*i1 + 2*i2 + 3*i3 + 4*i4 + 5*i5 + 6*i6 + 7*i7))
    (one : 1 ≤ i1) (two : 1 ≤ j1)
    (_mx : 1 ≤ i4+i5+i6+i7) (my : 1 ≤ j4+j5+j6+j7)
    (Q : Prop)
    (hit0 : 5 ≤ i3 → 1 ≤ j1 → 2 ≤ j7 → Q)
    (hit1 : 1 ≤ i1 → 2 ≤ i7 → 4 ≤ j3 → 1 ≤ j5 → Q)
    (hit2 : 3 ≤ i4 → 1 ≤ j1 → 2 ≤ j5 → Q)
    (hit3 : 1 ≤ i1 → 2 ≤ i7 → 1 ≤ j1 → 2 ≤ j5 → Q)
    (hit4 : 1 ≤ i1 → 2 ≤ i6 → 1 ≤ j1 → 2 ≤ j5 → Q)
    (hit5 : 1 ≤ i1 → 2 ≤ i5 → 3 ≤ j4 → Q)
    (hit6 : 1 ≤ i1 → 2 ≤ i5 → 1 ≤ j1 → 2 ≤ j7 → Q)
    (hit7 : 1 ≤ i1 → 2 ≤ i5 → 1 ≤ j1 → 2 ≤ j6 → Q)
    (hit8 : 1 ≤ i1 → 2 ≤ i5 → 1 ≤ j1 → 2 ≤ j5 → Q)
    (hit9 : 1 ≤ i5 → 1 ≤ i6 → 1 ≤ j1 → 1 ≤ j3 → 1 ≤ j5 → Q)
    (hit10 : 2 ≤ i5 → 1 ≤ j1 → 1 ≤ j3 → 1 ≤ j7 → Q)
    (hit11 : 2 ≤ i5 → 1 ≤ j1 → 1 ≤ j2 → 1 ≤ j7 → Q)
    (hit12 : 1 ≤ i4 → 1 ≤ i5 → 1 ≤ j1 → 2 ≤ j5 → Q)
    (hit13 : 1 ≤ i3 → 1 ≤ i6 → 1 ≤ j1 → 2 ≤ j5 → Q)
    (hit14 : 1 ≤ i1 → 2 ≤ i5 → 1 ≤ j4 → 1 ≤ j7 → Q)
    (hit15 : 1 ≤ i1 → 1 ≤ i2 → 1 ≤ i6 → 2 ≤ j5 → Q)
    (hit16 : 2 ≤ i4 → 1 ≤ j1 → 1 ≤ j7 → Q)
    (hit17 : 2 ≤ i4 → 1 ≤ j1 → 1 ≤ j6 → Q)
    (hit18 : 1 ≤ i1 → 1 ≤ i7 → 2 ≤ j4 → Q)
    (hit19 : 1 ≤ i1 → 1 ≤ i7 → 1 ≤ j3 → 1 ≤ j4 → Q)
    (hit20 : 1 ≤ i1 → 1 ≤ i7 → 1 ≤ j1 → 1 ≤ j7 → Q)
    (hit21 : 1 ≤ i1 → 1 ≤ i7 → 1 ≤ j1 → 1 ≤ j6 → Q)
    (hit22 : 1 ≤ i1 → 1 ≤ i6 → 2 ≤ j4 → Q)
    (hit23 : 1 ≤ i1 → 1 ≤ i6 → 1 ≤ j1 → 1 ≤ j7 → Q)
    (hit24 : 1 ≤ i1 → 1 ≤ i6 → 1 ≤ j1 → 1 ≤ j6 → Q)
    (hit25 : 1 ≤ i1 → 1 ≤ i6 → 1 ≤ i7 → 1 ≤ j1 → 2 ≤ j5 → Q)
    (hit26 : 1 ≤ i1 → 2 ≤ i5 → 1 ≤ j1 → 1 ≤ j6 → 1 ≤ j7 → Q)
    : Q := by
  have cut0 : 3 + 5*i1 + 4*i2 + 3*i3 + 2*i4 + 1*i5 + 4*j1 + 2*j2 ≤ 1*i7 + 2*j4 + 4*j5 + 6*j6 + 8*j7 := by linarith only [sx,sy]
  have cut1 : 7 + 12*i1 + 10*i2 + 8*i3 + 6*i4 + 4*i5 + 2*i6 + 9*j1 + 4*j2 ≤ 1*j3 + 6*j4 + 11*j5 + 16*j6 + 21*j7 := by linarith only [sx,sy]
  have cut2 : 5 + 7*i1 + 4*i2 + 1*i3 + 8*j1 + 6*j2 + 4*j3 + 2*j4 ≤ 2*i4 + 5*i5 + 8*i6 + 11*i7 + 2*j6 + 4*j7 := by linarith only [sx,sy]
  have cut3 : 2 + 3*i1 + 2*i2 + 1*i3 + 3*j1 + 2*j2 + 1*j3 ≤ 1*i5 + 2*i6 + 3*i7 + 1*j5 + 2*j6 + 3*j7 := by linarith only [sx,sy]
  have cut4 : 3 + 4*i1 + 2*i2 + 5*j1 + 4*j2 + 3*j3 + 2*j4 + 1*j5 ≤ 2*i4 + 4*i5 + 6*i6 + 8*i7 + 1*j7 := by linarith only [sx,sy]
  have cut5 : 5 + 8*i1 + 6*i2 + 4*i3 + 2*i4 + 7*j1 + 4*j2 + 1*j3 ≤ 2*i6 + 4*i7 + 2*j4 + 5*j5 + 8*j6 + 11*j7 := by linarith only [sx,sy]
  have cut6 : 7 + 9*i1 + 4*i2 + 12*j1 + 10*j2 + 8*j3 + 6*j4 + 4*j5 + 2*j6 ≤ 1*i3 + 6*i4 + 11*i5 + 16*i6 + 21*i7 := by linarith only [sx,sy]
  clear sx sy
  by_cases gi6_1 : 1 ≤ i6
  · by_cases gj6_1 : 1 ≤ j6
    · exact hit24 one gi6_1 two gj6_1
    by_cases gj7_1 : 1 ≤ j7
    · exact hit23 one gi6_1 two gj7_1
    by_cases gj4_2 : 2 ≤ j4
    · exact hit22 one gi6_1 gj4_2
    by_cases gi2_1 : 1 ≤ i2
    · by_cases gj5_2 : 2 ≤ j5
      · exact hit15 one gi2_1 gi6_1 gj5_2
      by_cases gj4_1 : 1 ≤ j4
      · exact hit19 one (by clear cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega) gj4_1
      exact hit1 one (by clear cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 _mx; omega)
    by_cases gi3_1 : 1 ≤ i3
    · by_cases gj5_2 : 2 ≤ j5
      · exact hit13 gi3_1 gi6_1 two gj5_2
      by_cases gj4_1 : 1 ≤ j4
      · exact hit19 one (by clear cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega) gj4_1
      exact hit1 one (by clear cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 _mx; omega)
    by_cases gi6_2 : 2 ≤ i6
    · by_cases gj5_2 : 2 ≤ j5
      · exact hit4 one gi6_2 two gj5_2
      by_cases gj4_1 : 1 ≤ j4
      · exact hit19 one (by clear cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega) gj4_1
      exact hit1 one (by clear cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 _mx; omega)
    by_cases gi5_2 : 2 ≤ i5
    · by_cases gj5_2 : 2 ≤ j5
      · exact hit8 one gi5_2 two gj5_2
      by_cases gj4_1 : 1 ≤ j4
      · exact hit19 one (by clear cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega) gj4_1
      exact hit1 one (by clear cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 _mx; omega)
    by_cases gi7_2 : 2 ≤ i7
    · by_cases gj5_2 : 2 ≤ j5
      · exact hit3 one gi7_2 two gj5_2
      by_cases gj4_1 : 1 ≤ j4
      · exact hit19 one (by clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega) gj4_1
      exact hit1 one gi7_2 (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 _mx; omega)
    by_cases gi4_3 : 3 ≤ i4
    · exact hit2 gi4_3 two (by clear cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega)
    by_cases gj3_1 : 1 ≤ j3
    · exact hit9 (by clear cut0 cut1 cut3 cut4 cut5 cut6 _mx my; omega) gi6_1 two gj3_1 (by clear cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega)
    exact hit25 one gi6_1 (by clear cut0 cut1 cut3 cut4 cut5 cut6 _mx my; omega) two (by clear cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega)
  by_cases gi7_1 : 1 ≤ i7
  · by_cases gj6_1 : 1 ≤ j6
    · exact hit21 one gi7_1 two gj6_1
    by_cases gj7_1 : 1 ≤ j7
    · exact hit20 one gi7_1 two gj7_1
    by_cases gj4_2 : 2 ≤ j4
    · exact hit18 one gi7_1 gj4_2
    by_cases gj3_1 : 1 ≤ j3
    · by_cases gj4_1 : 1 ≤ j4
      · exact hit19 one gi7_1 gj3_1 gj4_1
      by_cases gi7_2 : 2 ≤ i7
      · by_cases gj5_2 : 2 ≤ j5
        · exact hit3 one gi7_2 two gj5_2
        exact hit1 one gi7_2 (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 _mx; omega)
      by_cases gi5_2 : 2 ≤ i5
      · exact hit8 one gi5_2 two (by clear cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega)
      exact hit2 (by clear cut0 cut1 cut3 cut4 cut5 cut6 _mx my; omega) two (by clear cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega)
    by_cases gi7_2 : 2 ≤ i7
    · exact hit3 one gi7_2 two (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega)
    by_cases gi5_2 : 2 ≤ i5
    · exact hit8 one gi5_2 two (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega)
    by_cases gi5_1 : 1 ≤ i5
    · exact hit12 (by clear cut0 cut1 cut3 cut4 cut5 cut6 _mx my; omega) gi5_1 two (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega)
    exact hit2 (by clear cut0 cut1 cut3 cut4 cut5 cut6 _mx my; omega) two (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega)
  by_cases gi4_2 : 2 ≤ i4
  · by_cases gj6_1 : 1 ≤ j6
    · exact hit17 gi4_2 two gj6_1
    by_cases gj7_1 : 1 ≤ j7
    · exact hit16 gi4_2 two gj7_1
    by_cases gi5_1 : 1 ≤ i5
    · by_cases gj5_2 : 2 ≤ j5
      · exact hit12 (by clear cut0 cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega) gi5_1 two gj5_2
      exact hit5 one (by clear cut0 cut1 cut2 cut4 cut5 cut6 _mx my; omega) (by clear cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega)
    exact hit2 (by clear cut0 cut1 cut2 cut3 cut5 cut6 _mx my; omega) two (by clear cut0 cut1 cut2 cut4 cut5 cut6 _mx my; omega)
  by_cases gi5_2 : 2 ≤ i5
  · by_cases gj5_2 : 2 ≤ j5
    · exact hit8 one gi5_2 two gj5_2
    by_cases gj6_2 : 2 ≤ j6
    · exact hit7 one gi5_2 two gj6_2
    by_cases gj7_2 : 2 ≤ j7
    · exact hit6 one gi5_2 two gj7_2
    by_cases gj4_3 : 3 ≤ j4
    · exact hit5 one gi5_2 gj4_3
    by_cases gj2_1 : 1 ≤ j2
    · exact hit11 gi5_2 two gj2_1 (by clear cut1 cut2 cut3 cut4 cut5 cut6 _mx my; omega)
    by_cases gj3_1 : 1 ≤ j3
    · exact hit10 gi5_2 two gj3_1 (by clear cut0 cut1 cut2 cut3 cut4 cut6 _mx my; omega)
    by_cases gj4_1 : 1 ≤ j4
    · exact hit14 one gi5_2 gj4_1 (by clear cut0 cut1 cut2 cut3 cut4 cut6 _mx my; omega)
    exact hit26 one gi5_2 two (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega) (by clear cut0 cut2 cut3 cut4 cut5 cut6 _mx my; omega)
  exact hit0 (by clear cut0 cut1 cut2 cut3 cut4 cut5 _mx my; omega) two (by clear cut0 cut1 cut2 cut3 cut5 cut6 _mx my; omega)

section
variable (wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ)
  (hw : ∀ {V : Type} [DecidableEq V] (a : Bool → V) i, wt a i = (if a false = i then 1 else 0) + (if a true = i then 1 else 0))
variable (W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop)
  (hW : ∀ {V F : Type} [DecidableEq V] [DecidableEq F] (L : List ((Bool → V) × (Bool → F))) C,
    W L C ↔ (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l))
variable (O : ∀ {V F : Type}, List ((Bool → V) × (Bool → F)) → Prop)
  (hO : ∀ {V F : Type} (L : List ((Bool → V) × (Bool → F))), O L ↔
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a)
variable (P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
  (hP : ∀ x y I J, P x y I J ↔ ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L)
variable (T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop)
  (hT : ∀ a b x y A B, T a b x y A B ↔ ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C)

include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk0 : T 1 3 2 3 (1 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 0) (5 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 3
    [5233, 2231, 2311, 3412, 3020, 3401, 4002, 4122] [53, 12, 42, 41, 40, 32, 23, 21, 31, 30, 2, 0]
    [53, 42, 41, 40, 32, 31, 30, 23, 21, 12, 2, 0] [53, 23, 12, 42, 32, 2, 41, 31, 21, 40, 30, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk1 : T 3 1 2 3 (5 ::ₘ 0) (1 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 3
    [2122, 102, 120, 1101, 2232] [23, 22, 12, 11, 10, 2, 0]
    [23, 22, 12, 11, 10, 2, 0] [23, 22, 12, 2, 11, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk2 : T 3 2 2 3 (5 ::ₘ 0) (1 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 3
    [202, 120, 2103, 2132, 1121] [23, 22, 20, 13, 11, 12, 10, 2, 0]
    [23, 22, 20, 13, 11, 12, 10, 2, 0] [23, 13, 22, 12, 2, 11, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk3 : T 1 4 2 3 (5 ::ₘ 0) (1 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [102, 120, 1101, 2122] [22, 12, 11, 10, 2, 0]
    [22, 12, 11, 10, 2, 0] [22, 12, 2, 11, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk4 : T 2 4 2 3 (4 ::ₘ 0) (1 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [2002, 2120, 102, 1121] [22, 20, 11, 12, 10, 2, 0]
    [22, 20, 11, 12, 10, 2, 0] [22, 12, 2, 11, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk5 : T 2 5 2 3 (1 ::ₘ 3 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [1211, 3010, 3201, 210] [31, 30, 11, 21, 20, 1, 0]
    [31, 30, 21, 20, 11, 1, 0] [31, 11, 21, 1, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk6 : T 4 2 2 3 (0) (1 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [102, 120, 1101] [12, 11, 10, 2, 0]
    [12, 11, 10, 2, 0] [12, 2, 11, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk7 : T 2 3 2 4 (4 ::ₘ 0) (1 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [2020, 2102, 120, 1101] [22, 20, 12, 11, 10, 2, 0]
    [22, 20, 12, 11, 10, 2, 0] [22, 12, 2, 11, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk8 : T 1 4 2 4 (1 ::ₘ 4 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [1200, 210, 201, 3211] [31, 21, 10, 20, 1, 0]
    [31, 21, 20, 10, 1, 0] [31, 21, 1, 10, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk9 : T 4 2 2 0 (0) (1 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 1 2
    [112, 121, 1110] [12, 10, 11, 2, 1]
    [12, 11, 10, 2, 1] [12, 2, 11, 1, 10] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk10 : T 3 2 2 4 (1 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [1200, 210, 201] [21, 10, 20, 1, 0]
    [21, 20, 10, 1, 0] [21, 1, 10, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk11 : T 1 3 2 5 (1 ::ₘ 4 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 1
    [1000, 200, 2201, 3211] [31, 21, 20, 10, 0]
    [31, 21, 20, 10, 0] [31, 21, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk12 : T 3 1 2 5 (1 ::ₘ 0) (0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 1
    [2000, 1000, 2210] [21, 20, 10, 0]
    [21, 20, 10, 0] [21, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk13 : T 1 5 3 3 (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) (1 ::ₘ 7 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 5 3
    [5133, 1032, 1223, 230, 302, 2320, 3422, 4421] [53, 41, 42, 32, 30, 23, 22, 20, 13, 12, 3, 2, 0]
    [53, 42, 41, 32, 30, 23, 22, 20, 13, 12, 3, 2, 0] [53, 23, 13, 3, 42, 32, 22, 12, 2, 41, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk14 : T 5 1 3 3 (1 ::ₘ 7 ::ₘ 0) (3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 5
    [3351, 3210, 2312, 3002, 203, 2023, 2234, 2144] [35, 32, 31, 30, 14, 24, 23, 22, 21, 20, 3, 2, 0]
    [35, 32, 31, 30, 24, 23, 22, 21, 20, 14, 3, 2, 0] [35, 24, 14, 23, 3, 32, 22, 2, 31, 21, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk15 : T 1 3 3 3 (4 ::ₘ 4 ::ₘ 0) (1 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [202, 122, 220, 1123, 2201, 3133] [33, 22, 21, 20, 13, 12, 2, 0]
    [33, 22, 21, 20, 13, 12, 2, 0] [33, 13, 22, 12, 2, 21, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk16 : T 1 3 3 3 (1 ::ₘ 7 ::ₘ 0) (1 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [1022, 220, 202, 2223, 2201, 3233] [33, 23, 22, 21, 20, 12, 2, 0]
    [33, 23, 22, 21, 20, 12, 2, 0] [33, 23, 22, 12, 2, 21, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk17 : T 2 3 3 3 (1 ::ₘ 6 ::ₘ 0) (1 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [2212, 330, 3230, 2032, 202, 2122] [33, 30, 23, 21, 12, 22, 20, 3, 2, 0]
    [33, 30, 23, 21, 22, 20, 12, 3, 2, 0] [33, 23, 3, 12, 22, 2, 21, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk18 : T 3 1 3 3 (1 ::ₘ 5 ::ₘ 0) (4 ::ₘ 4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [3211, 1022, 220, 202, 2210, 3331] [33, 31, 22, 21, 20, 12, 2, 0]
    [33, 31, 22, 21, 20, 12, 2, 0] [33, 22, 12, 2, 31, 21, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk19 : T 3 1 3 3 (1 ::ₘ 5 ::ₘ 0) (1 ::ₘ 7 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [3022, 1222, 220, 202, 2201, 3332] [33, 32, 12, 22, 21, 20, 2, 0]
    [33, 32, 22, 21, 20, 12, 2, 0] [33, 32, 12, 22, 2, 21, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk20 : T 3 2 3 3 (1 ::ₘ 5 ::ₘ 0) (1 ::ₘ 6 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [1222, 3003, 3032, 3220, 202, 2221] [33, 32, 30, 21, 12, 22, 20, 3, 2, 0]
    [33, 32, 30, 21, 22, 20, 12, 3, 2, 0] [33, 3, 32, 12, 22, 2, 21, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk21 : T 3 3 3 3 (1 ::ₘ 5 ::ₘ 0) (1 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 3
    [1022, 3230, 3002, 3223, 202, 2231] [33, 32, 30, 21, 23, 22, 20, 12, 2, 0]
    [33, 32, 30, 21, 23, 22, 20, 12, 2, 0] [33, 23, 32, 22, 12, 2, 21, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk22 : T 2 3 3 3 (5 ::ₘ 0) (1 ::ₘ 3 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 3
    [2030, 2103, 132, 120, 1121] [23, 20, 13, 11, 12, 10, 3, 2, 0]
    [23, 20, 13, 11, 12, 10, 3, 2, 0] [23, 13, 3, 12, 2, 11, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk23 : T 2 4 3 3 (5 ::ₘ 0) (1 ::ₘ 2 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 3
    [2003, 2130, 102, 123, 1131] [23, 20, 11, 13, 12, 10, 3, 2, 0]
    [23, 20, 11, 13, 12, 10, 3, 2, 0] [23, 13, 3, 12, 2, 11, 20, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk24 : T 3 1 3 3 (4 ::ₘ 0) (1 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 3
    [2022, 120, 102, 1101, 2232] [23, 22, 12, 11, 10, 2, 0]
    [23, 22, 12, 11, 10, 2, 0] [23, 22, 12, 2, 11, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk25 : T 4 1 3 3 (3 ::ₘ 0) (1 ::ₘ 5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 3
    [2020, 2002, 1121, 1022, 2230] [23, 22, 20, 11, 12, 2, 0]
    [23, 22, 20, 12, 11, 2, 0] [23, 22, 12, 2, 11, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk26 : T 1 3 3 3 (1 ::ₘ 5 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [1011, 210, 201, 2202, 3222] [32, 22, 21, 20, 11, 1, 0]
    [32, 22, 21, 20, 11, 1, 0] [32, 22, 21, 11, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk27 : T 4 2 3 3 (1 ::ₘ 2 ::ₘ 0) (5 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 3 2
    [1311, 2010, 2301, 312, 320] [32, 11, 31, 30, 21, 20, 2, 1, 0]
    [32, 31, 30, 21, 20, 11, 2, 1, 0] [32, 2, 11, 31, 21, 1, 30, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk28 : T 1 4 3 3 (4 ::ₘ 0) (1 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [102, 120, 1101, 2022] [22, 12, 11, 10, 2, 0]
    [22, 12, 11, 10, 2, 0] [22, 12, 2, 11, 10, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk29 : T 4 1 3 3 (1 ::ₘ 0) (4 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [1011, 2001, 2010, 2220] [22, 21, 20, 11, 1, 0]
    [22, 21, 20, 11, 1, 0] [22, 21, 11, 1, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hT in
set_option maxHeartbeats 1600000 in
theorem disk30 : T 4 4 3 3 (1 ::ₘ 0) (1 ::ₘ 0) := by
  exact readTile @wt @hw @W @hW T hT _ _ _ _ _ _ 2 2
    [1022, 220, 202, 2201] [22, 21, 20, 12, 2, 0]
    [22, 21, 20, 12, 2, 0] [22, 12, 2, 21, 20, 0] (by dsimp only; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
include hw hW hO hP hT in
set_option maxHeartbeats 8000000 in
theorem boundCD {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : 2 + I.sum = 2*(I.card + J.card + 2)) (sy : 3 + J.sum = 2 + I.sum)
    (one : 1 ∈ I) (two : 1 ∈ J) (mx : ∃ i ∈ 2 ::ₘ I, 4 ≤ i) (my : ∃ j ∈ 3 ::ₘ J, 4 ≤ j)
    (hi' : ∀ i ∈ 2 ::ₘ I, i ≤ 7) (hj' : ∀ j ∈ 3 ::ₘ J, j ≤ 7) : P 2 3 I J := by
  obtain ⟨ci,si⟩ := tally hi (fun i h => hi' i (Multiset.mem_cons_of_mem h))
  obtain ⟨cj,sj⟩ := tally hj (fun j h => hj' j (Multiset.mem_cons_of_mem h))
  refine arithmeticCD
    (I.count 1) (I.count 2) (I.count 3) (I.count 4) (I.count 5) (I.count 6) (I.count 7)
    (J.count 1) (J.count 2) (J.count 3) (J.count 4) (J.count 5) (J.count 6) (J.count 7)
    (by rwa [← si, ← ci, ← cj]) (by rwa [← si, ← sj])
    (Multiset.count_pos.mpr one) (Multiset.count_pos.mpr two)
    (largeCount (by decide) hi' mx) (largeCount (by decide) hj' my) _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u1 u4 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk0 @wt @hw @W @hW T hT)
      (pay (stock (a:=4) (stock (a:=1) (stock (a:=4) (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u4 (by decide)) u4 (by decide)) u4 (by decide)) u1 (by decide)) u4 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (stock (a:=5) (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) u12 (by decide)) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u5 u8 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk1 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=5) (Multiset.zero_le _) u5 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (stock (a:=1) (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) u8 (by decide)) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u5 u8 u11
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk2 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=5) (Multiset.zero_le _) u5 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=4) (stock (a:=1) (stock (a:=4) (Multiset.zero_le _) u11 (by decide)) u8 (by decide)) u11 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u5 u8 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk3 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=5) (Multiset.zero_le _) u5 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u5 u8 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk3 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=5) (Multiset.zero_le _) u5 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u4 u8 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk4 @wt @hw @W @hW T hT)
      (pay (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u4 (by decide)) u4 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u4 u8 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk4 @wt @hw @W @hW T hT)
      (pay (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u4 (by decide)) u4 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u3 u5 u8 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk3 @wt @hw @W @hW T hT)
      (pay (stock (a:=3) (stock (a:=5) (Multiset.zero_le _) u5 (by decide)) u3 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u3 u4 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk5 @wt @hw @W @hW T hT)
      (pay (stock (a:=4) (stock (a:=1) (stock (a:=3) (Multiset.zero_le _) u3 (by decide)) u1 (by decide)) u4 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (Multiset.zero_le _) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u7 u8 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk6 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (Multiset.zero_le _) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u7 u8 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk6 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (Multiset.zero_le _) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u7 u8 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk6 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (Multiset.zero_le _) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u7 u8 u11
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk6 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (Multiset.zero_le _) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=4) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u11 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u6 u8 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk6 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (Multiset.zero_le _) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u6 u8 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk6 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (Multiset.zero_le _) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u6 u8 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk6 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (Multiset.zero_le _) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u6 u8 u11
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk6 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (Multiset.zero_le _) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=4) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u11 (by decide)) (by decide) (by decide))
      (by decide)

include hw hW hO hP hT in
set_option maxHeartbeats 8000000 in
theorem boundCE {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : 2 + I.sum = 2*(I.card + J.card + 2)) (sy : 4 + J.sum = 2 + I.sum)
    (one : 1 ∈ I) (two : 1 ∈ J) (mx : ∃ i ∈ 2 ::ₘ I, 4 ≤ i)
    (hi' : ∀ i ∈ 2 ::ₘ I, i ≤ 7) (hj' : ∀ j ∈ 4 ::ₘ J, j ≤ 7) : P 2 4 I J := by
  obtain ⟨ci,si⟩ := tally hi (fun i h => hi' i (Multiset.mem_cons_of_mem h))
  obtain ⟨cj,sj⟩ := tally hj (fun j h => hj' j (Multiset.mem_cons_of_mem h))
  refine arithmeticCE
    (I.count 1) (I.count 2) (I.count 3) (I.count 4) (I.count 5) (I.count 6) (I.count 7)
    (J.count 1) (J.count 2) (J.count 3) (J.count 4) (J.count 5) (J.count 6) (J.count 7)
    (by rwa [← si, ← ci, ← cj]) (by rwa [← si, ← sj])
    (Multiset.count_pos.mpr one) (Multiset.count_pos.mpr two)
    (largeCount (by decide) hi' mx)  _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u4 u8 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk7 @wt @hw @W @hW T hT)
      (pay (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u4 (by decide)) u4 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u4 u8 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk7 @wt @hw @W @hW T hT)
      (pay (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u4 (by decide)) u4 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u4 u8 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk7 @wt @hw @W @hW T hT)
      (pay (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u4 (by decide)) u4 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u3 u4 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk8 @wt @hw @W @hW T hT)
      (pay (stock (a:=3) (stock (a:=1) (stock (a:=4) (Multiset.zero_le _) u4 (by decide)) u1 (by decide)) u3 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (Multiset.zero_le _) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u7 u8 u10
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk9 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (Multiset.zero_le _) u7 (by decide)) (by decide) (by decide))
      ⟨(stock (a:=1) (stock (a:=3) (Multiset.zero_le _) u10 (by decide)) u8 (by decide)),by simp⟩
      (by decide)
  · intro u1 u7 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk10 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (Multiset.zero_le _) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u7 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk10 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (Multiset.zero_le _) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u7 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk10 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u7 u11
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk10 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=4) (Multiset.zero_le _) u11 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u6 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk10 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (Multiset.zero_le _) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u6 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk10 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (Multiset.zero_le _) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u6 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk10 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u6 u11
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk10 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=4) (Multiset.zero_le _) u11 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u5 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk10 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (Multiset.zero_le _) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u5 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk10 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (Multiset.zero_le _) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u5 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk10 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u5 u11
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk10 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=4) (Multiset.zero_le _) u11 (by decide)) (by decide) (by decide))
      (by decide)

include hw hW hO hP hT in
set_option maxHeartbeats 8000000 in
theorem boundCF {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : 2 + I.sum = 2*(I.card + J.card + 2)) (sy : 5 + J.sum = 2 + I.sum)
    (one : 1 ∈ I) (two : 1 ∈ J) (mx : ∃ i ∈ 2 ::ₘ I, 4 ≤ i)
    (hi' : ∀ i ∈ 2 ::ₘ I, i ≤ 7) (hj' : ∀ j ∈ 5 ::ₘ J, j ≤ 7) : P 2 5 I J := by
  obtain ⟨ci,si⟩ := tally hi (fun i h => hi' i (Multiset.mem_cons_of_mem h))
  obtain ⟨cj,sj⟩ := tally hj (fun j h => hj' j (Multiset.mem_cons_of_mem h))
  refine arithmeticCF
    (I.count 1) (I.count 2) (I.count 3) (I.count 4) (I.count 5) (I.count 6) (I.count 7)
    (J.count 1) (J.count 2) (J.count 3) (J.count 4) (J.count 5) (J.count 6) (J.count 7)
    (by rwa [← si, ← ci, ← cj]) (by rwa [← si, ← sj])
    (Multiset.count_pos.mpr one) (Multiset.count_pos.mpr two)
    (largeCount (by decide) hi' mx)  _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u1 u4 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk11 @wt @hw @W @hW T hT)
      (pay (stock (a:=4) (stock (a:=1) (stock (a:=4) (Multiset.zero_le _) u4 (by decide)) u1 (by decide)) u4 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (Multiset.zero_le _) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u4 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk11 @wt @hw @W @hW T hT)
      (pay (stock (a:=4) (stock (a:=1) (stock (a:=4) (Multiset.zero_le _) u4 (by decide)) u1 (by decide)) u4 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (Multiset.zero_le _) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u4 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk11 @wt @hw @W @hW T hT)
      (pay (stock (a:=4) (stock (a:=1) (stock (a:=4) (Multiset.zero_le _) u4 (by decide)) u1 (by decide)) u4 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u3 u4 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk11 @wt @hw @W @hW T hT)
      (pay (stock (a:=3) (stock (a:=1) (stock (a:=4) (Multiset.zero_le _) u4 (by decide)) u1 (by decide)) u3 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (Multiset.zero_le _) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u7 u8 u10
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk9 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (Multiset.zero_le _) u7 (by decide)) (by decide) (by decide))
      ⟨(stock (a:=1) (stock (a:=3) (Multiset.zero_le _) u10 (by decide)) u8 (by decide)),by simp⟩
      (by decide)
  · intro u1 u7 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk12 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (Multiset.zero_le _) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u7 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk12 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (Multiset.zero_le _) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u7 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk12 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u7 u11
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk12 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=4) (Multiset.zero_le _) u11 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u6 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk12 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (Multiset.zero_le _) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u6 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk12 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (Multiset.zero_le _) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u6 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk12 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u6 u11
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk12 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=4) (Multiset.zero_le _) u11 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u5 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk12 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (Multiset.zero_le _) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u5 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk12 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (Multiset.zero_le _) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u5 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk12 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u5 u11
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk12 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=4) (Multiset.zero_le _) u11 (by decide)) (by decide) (by decide))
      (by decide)

include hw hW hO hP hT in
set_option maxHeartbeats 8000000 in
theorem boundDD {I J : Multiset ℕ}
    (ih : ∀ u v (K L : Multiset ℕ), K.card + L.card < I.card + J.card →
      2 ≤ u → 2 ≤ v → (∀ i ∈ K, 1 ≤ i) → (∀ j ∈ L, 1 ≤ j) →
      u + K.sum = 2*(K.card + L.card + 2) → v + L.sum = u + K.sum → P u v K L)
    (hi : ∀ a ∈ I, 1 ≤ a) (hj : ∀ b ∈ J, 1 ≤ b)
    (sx : 3 + I.sum = 2*(I.card + J.card + 2)) (sy : 3 + J.sum = 3 + I.sum)
    (one : 1 ∈ I) (two : 1 ∈ J) (mx : ∃ i ∈ 3 ::ₘ I, 4 ≤ i) (my : ∃ j ∈ 3 ::ₘ J, 4 ≤ j)
    (hi' : ∀ i ∈ 3 ::ₘ I, i ≤ 7) (hj' : ∀ j ∈ 3 ::ₘ J, j ≤ 7) : P 3 3 I J := by
  obtain ⟨ci,si⟩ := tally hi (fun i h => hi' i (Multiset.mem_cons_of_mem h))
  obtain ⟨cj,sj⟩ := tally hj (fun j h => hj' j (Multiset.mem_cons_of_mem h))
  refine arithmeticDD
    (I.count 1) (I.count 2) (I.count 3) (I.count 4) (I.count 5) (I.count 6) (I.count 7)
    (J.count 1) (J.count 2) (J.count 3) (J.count 4) (J.count 5) (J.count 6) (J.count 7)
    (by rwa [← si, ← ci, ← cj]) (by rwa [← si, ← sj])
    (Multiset.count_pos.mpr one) (Multiset.count_pos.mpr two)
    (largeCount (by decide) hi' mx) (largeCount (by decide) hj' my) _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u3 u8 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk13 @wt @hw @W @hW T hT)
      (pay (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) u3 (by decide)) u3 (by decide)) u3 (by decide)) u3 (by decide)) u3 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (stock (a:=1) (stock (a:=7) (Multiset.zero_le _) u14 (by decide)) u8 (by decide)) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u7 u10 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk14 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (stock (a:=1) (stock (a:=7) (Multiset.zero_le _) u7 (by decide)) u1 (by decide)) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (stock (a:=3) (stock (a:=3) (stock (a:=3) (stock (a:=3) (Multiset.zero_le _) u10 (by decide)) u10 (by decide)) u10 (by decide)) u10 (by decide)) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u4 u8 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk15 @wt @hw @W @hW T hT)
      (pay (stock (a:=4) (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u4 (by decide)) u4 (by decide)) u4 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (stock (a:=1) (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) u8 (by decide)) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u7 u8 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk16 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (stock (a:=1) (stock (a:=7) (Multiset.zero_le _) u7 (by decide)) u1 (by decide)) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (stock (a:=1) (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) u8 (by decide)) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u6 u8 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk17 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=1) (stock (a:=6) (Multiset.zero_le _) u6 (by decide)) u1 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (stock (a:=1) (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) u8 (by decide)) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u5 u11
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk18 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=1) (stock (a:=5) (Multiset.zero_le _) u5 (by decide)) u1 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=4) (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u11 (by decide)) u11 (by decide)) u11 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u5 u8 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk19 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=1) (stock (a:=5) (Multiset.zero_le _) u5 (by decide)) u1 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (stock (a:=1) (stock (a:=7) (Multiset.zero_le _) u14 (by decide)) u8 (by decide)) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u5 u8 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk20 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=1) (stock (a:=5) (Multiset.zero_le _) u5 (by decide)) u1 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (stock (a:=1) (stock (a:=6) (Multiset.zero_le _) u13 (by decide)) u8 (by decide)) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u5 u8 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk21 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=1) (stock (a:=5) (Multiset.zero_le _) u5 (by decide)) u1 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (stock (a:=1) (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) u8 (by decide)) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u5 u6 u8 u10 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk22 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=5) (Multiset.zero_le _) u5 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (stock (a:=1) (stock (a:=3) (Multiset.zero_le _) u10 (by decide)) u8 (by decide)) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u5 u8 u10 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk22 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=5) (Multiset.zero_le _) u5 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (stock (a:=1) (stock (a:=3) (Multiset.zero_le _) u10 (by decide)) u8 (by decide)) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u5 u8 u9 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk23 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=5) (Multiset.zero_le _) u5 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (stock (a:=1) (stock (a:=2) (Multiset.zero_le _) u9 (by decide)) u8 (by decide)) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u4 u5 u8 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk24 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=4) (Multiset.zero_le _) u4 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (stock (a:=1) (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) u8 (by decide)) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u3 u6 u8 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk25 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=3) (Multiset.zero_le _) u3 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (stock (a:=1) (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) u8 (by decide)) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u5 u11 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk26 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=1) (stock (a:=5) (Multiset.zero_le _) u5 (by decide)) u1 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (stock (a:=4) (Multiset.zero_le _) u11 (by decide)) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u2 u6 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk27 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=1) (stock (a:=2) (Multiset.zero_le _) u2 (by decide)) u1 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u4 u8 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk28 @wt @hw @W @hW T hT)
      (pay (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u4 (by decide)) u4 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u4 u8 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk28 @wt @hw @W @hW T hT)
      (pay (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u4 (by decide)) u4 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u7 u11
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk29 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u11 (by decide)) u11 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u7 u10 u11
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk29 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=3) (stock (a:=4) (Multiset.zero_le _) u11 (by decide)) u10 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u7 u8 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk30 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u7 u8 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk30 @wt @hw @W @hW T hT)
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u7 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u6 u11
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk29 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=4) (stock (a:=4) (Multiset.zero_le _) u11 (by decide)) u11 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u6 u8 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk30 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=7) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u14 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u6 u8 u13
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk30 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u1 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (stock (a:=1) (Multiset.zero_le _) u8 (by decide)) u13 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u6 u7 u8 u12
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk16 @wt @hw @W @hW T hT)
      (pay (stock (a:=6) (stock (a:=1) (stock (a:=7) (Multiset.zero_le _) u7 (by decide)) u1 (by decide)) u6 (by decide)) (by decide) (by decide))
      (pay (stock (a:=5) (stock (a:=1) (stock (a:=5) (Multiset.zero_le _) u12 (by decide)) u8 (by decide)) u12 (by decide)) (by decide) (by decide))
      (by decide)
  · intro u1 u5 u8 u13 u14
    exact insertSphere @wt @hw @W @hW @O @hO P hP T hT ih hi hj sx sy
      (disk19 @wt @hw @W @hW T hT)
      (pay (stock (a:=5) (stock (a:=1) (stock (a:=5) (Multiset.zero_le _) u5 (by decide)) u1 (by decide)) u5 (by decide)) (by decide) (by decide))
      (pay (stock (a:=6) (stock (a:=1) (stock (a:=7) (Multiset.zero_le _) u14 (by decide)) u8 (by decide)) u13 (by decide)) (by decide) (by decide))
      (by decide)

end

end LeafBox

open Finset
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro x y I J ih hx hy hi hj sx sy one two mx my hi' hj' _ h
  let wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {V} [_] => fun (a : Bool → V) i => (if a false = i then 1 else 0) + (if a true = i then 1 else 0)
  let W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r ∈ L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 b) (r.2 false) = z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j = z i k) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b, z (r.1 false) (r.2 b) = z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j = z k j) ∧
    (∀ z : V → F → Bool, (∀ r ∈ L, ∀ b c, z (r.1 b) (r.2 c) = z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j = z k l)
  let O : ∀ {V F : Type}, List ((Bool → V) × (Bool → F)) → Prop := fun {_ _} L =>
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
  let P : ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun x y I J =>
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List ((Bool → V) × (Bool → F))) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧
    W L C ∧ O L
  let T : ℕ → ℕ → ℕ → ℕ → Multiset ℕ → Multiset ℕ → Prop := fun a b x y A B =>
    ∃ (n m : ℕ) (L : List ((Bool → Option (Fin n)) × (Bool → Option (Fin m))))
      (C : Option (Fin n) → Option (Fin m) → Prop) (i : Option (Fin n)) (j : Option (Fin m)),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    d none = a ∧ t none = b ∧
    univ.val.map (d ∘ some) = (if x = 0 then A else x ::ₘ A) ∧
    univ.val.map (t ∘ some) = (if y = 0 then B else y ::ₘ B) ∧
    (if i.isSome then d i = x ∧ x ≠ 0 else x = 0) ∧
    (if j.isSome then t j = y ∧ y ≠ 0 else y = 0) ∧
    C none none ∧ C i j ∧ W L C
  rcases h with ⟨rfl,l,r⟩|⟨rfl,rfl⟩
  · rcases show y=3 ∨ y=4 ∨ y=5 by omega with rfl|rfl|rfl
    · exact LeafBox.boundCD @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
        P (by intros; rfl) T (by intros; rfl)
        ih hi hj sx sy one two mx my hi' hj'
    · exact LeafBox.boundCE @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
        P (by intros; rfl) T (by intros; rfl)
        ih hi hj sx sy one two mx hi' hj'
    · exact LeafBox.boundCF @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
        P (by intros; rfl) T (by intros; rfl)
        ih hi hj sx sy one two mx hi' hj'
  · exact LeafBox.boundDD @wt (by intros; rfl) @W (by intros; rfl) @O (by intros; rfl)
        P (by intros; rfl) T (by intros; rfl)
        ih hi hj sx sy one two mx my hi' hj'
