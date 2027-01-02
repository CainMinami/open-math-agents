import OMAReductions.R_OeisA259667_conjecture_1_R3_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Let N = 2*4^w - 1.  For w with 600 < w <= 1200 and w % 3 = 2, the hypothesis
says that the base-3 digits of N in positions 1 to 9 are all different from 2.
Among the 200 values w = 602, 605, ..., 1199 only w = 623, 809, 902, 926, 983,
998, 1079, 1136, 1142, 1145 satisfy it, and for each of them one of the digits
in positions 10 to 15 of N equals 2.  A single kernel decision over the 200
values checks that for each w either the hypothesis fails or one of the digits
10, 11, 12, 13, 14, 15 of N is 2.
-/

namespace OMA.P_OeisA259667_conjecture_1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1

/-- The hypothesis of the step: no digit 2 among the first nine digits of N/3. -/
private def hypF (w : ℕ) : Bool :=
  (List.range 9).all (fun i =>
    ((2 * 4 ^ (w % 3 ^ 9) - 1) / 3 ^ 1 % 3 ^ 9) / 3 ^ i % 3 != 2)

/-- Candidate positions of a digit 2 in the conclusion. -/
private def pos : List ℕ := [10, 11, 12, 13, 14, 15]

/-- Some digit of N in a position from `pos` equals 2. -/
private def conclF (w : ℕ) : Bool :=
  pos.any (fun j => (2 * 4 ^ w - 1) / 3 ^ j % 3 == 2)

private def goodW (w : ℕ) : Bool := !hypF w || conclF w

private theorem big :
    ((List.range 200).map (fun t => 602 + 3 * t)).all goodW = true := by
  decide +kernel

private theorem pos_ok : pos.all (fun j => decide (10 ≤ j)) = true := by
  decide +kernel

end OMA.P_OeisA259667_conjecture_1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R3_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro w hlo hhi hw3 hw3le hhyp
  have ht : (w - 602) / 3 < 200 := by omega
  have hweq : 602 + 3 * ((w - 602) / 3) = w := by omega
  have hB := List.all_eq_true.mp
    OMA.P_OeisA259667_conjecture_1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1.big
    (602 + 3 * ((w - 602) / 3))
    (List.mem_map.mpr ⟨(w - 602) / 3, List.mem_range.mpr ht, rfl⟩)
  rw [hweq] at hB
  have hhypT : OMA.P_OeisA259667_conjecture_1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1.hypF w = true := by
    unfold OMA.P_OeisA259667_conjecture_1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1.hypF
    rw [List.all_eq_true]
    intro i hi
    have hi9 : i < 9 := List.mem_range.mp hi
    exact bne_iff_ne.mpr (hhyp i hi9)
  unfold OMA.P_OeisA259667_conjecture_1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1.goodW at hB
  rw [hhypT] at hB
  simp only [Bool.not_true, Bool.false_or] at hB
  unfold OMA.P_OeisA259667_conjecture_1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1.conclF at hB
  rw [List.any_eq_true] at hB
  obtain ⟨j, hj, hjr⟩ := hB
  have hj10 : 10 ≤ j :=
    of_decide_eq_true (List.all_eq_true.mp
      OMA.P_OeisA259667_conjecture_1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1.pos_ok j hj)
  refine ⟨j, hj10, ?_⟩
  simpa using hjr
