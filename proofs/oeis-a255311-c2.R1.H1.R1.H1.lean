import OMAReductions.R_oeis_a255311_c2_R1_H1_R1

-- Problem: oeis-a255311-c2.R1.H1.R1.H1
-- Credit: @parton69
-- Uses: @ckpxgfnksd-max for #428476, @adavidzh for #427967, @eltociear for the corrected statement.
-- Source: https://oeis.org/A255311

open OMA.S_oeis_a255311_c2 Finset Filter
open scoped Topology

private theorem gapDigit_lt_ten (i : ℕ) : digit i < 10 := by
  let L := (List.range (i + 1)).flatMap gapDigits
  change L.getD i 0 < 10
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem L 0 hi]
    have hm : L[i] ∈ (List.range (i + 1)).flatMap gapDigits := List.getElem_mem hi
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hm
    unfold gapDigits at hj
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hj)
  · rw [List.getD_eq_default L 0 (Nat.le_of_not_gt hi)]
    decide

theorem OMA.solution : OMA.R_oeis_a255311_c2_R1_H1_R1.H1 := by
  classical
  intro k _ _
  let block (i : ℕ) : Fin k → Fin 10 :=
    fun j => ⟨digit (i + j.val), gapDigit_lt_ten _⟩
  have total (N : ℕ) : (∑ w : Fin k → Fin 10, occurrences w N) = N := by
    calc
      _ = ∑ w : Fin k → Fin 10, ((range N).filter fun i => block i = w).card := by
        apply Finset.sum_congr rfl
        intro w _
        unfold occurrences
        apply congrArg Finset.card
        ext i
        simp only [Finset.mem_filter]
        apply and_congr_right
        intro _
        constructor
        · intro h
          exact funext fun j => Fin.ext (h j)
        · intro h j
          exact congrArg Fin.val (congrFun h j)
      _ = N := by
        rw [Finset.sum_card_fiberwise_eq_card_filter (range N) Finset.univ block]
        simp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hh : (∑ w : Fin k → Fin 10, (occurrences w N : ℝ)) = (N : ℝ) := by
    exact_mod_cast total N
  rw [← Finset.sum_div, hh, div_self (by positivity : (N : ℝ) ≠ 0)]
