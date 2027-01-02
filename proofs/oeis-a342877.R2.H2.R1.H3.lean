import OMAReductions.R_oeis_a342877_R2_H2_R1

open Finset OMA.S_oeis_a342877
open OMA.R_oeis_a342877_R2_H2_R1

/-!
Once the running average gap is at least nine tenths of the logarithm of the previous prime,
an exceedance pushes the next prime past that window, so the window contains no prime.
Indices before the threshold are charged to the cutoff.
-/

theorem OMA.solution : OMA.R_oeis_a342877_R2_H2_R1.H3 := by
  dsimp [H3]
  intro M hM n
  classical
  let p : ℕ → ℕ := fun i => Nat.nth Nat.Prime (i - 2)
  let f : ℕ → ℕ := fun i =>
    Nat.primeCounting (p i + ⌊(9 : ℝ) / 10 * Real.log (p i)⌋₊) - Nat.primeCounting (p i)
  let exceed := (Icc 3 n).filter fun i =>
    avg (i - 1) < (Nat.nth Nat.Prime (i - 1) : ℚ) - (p i : ℚ)
  let small := (Icc 3 n).filter fun i => i < M
  let zero := (Icc 3 n).filter fun i => f i = 0
  have hsub : exceed ⊆ small ∪ zero := by
    intro i hi
    obtain ⟨hiI, hex⟩ := mem_filter.mp hi
    by_cases hlt : i < M
    · exact mem_union_left _ (mem_filter.mpr ⟨hiI, hlt⟩)
    · have hge : M ≤ i := Nat.le_of_not_gt hlt
      have hi3 : 3 ≤ i := (mem_Icc.mp hiI).1
      have hidx : i - 2 < i - 1 := by omega
      have hple : p i < Nat.nth Nat.Prime (i - 1) :=
        (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hidx
      set next := Nat.nth Nat.Prime (i - 1)
      have hp_le_next : p i ≤ next := le_of_lt hple
      set D := next - p i
      have hnext : p i + D = next := Nat.add_sub_of_le hp_le_next
      have hprime_p : (p i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i - 2)
      have hlog : 0 ≤ Real.log (p i : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hprime_p.one_le)
      set L : ℝ := (9 : ℝ) / 10 * Real.log (p i : ℝ)
      have hL0 : 0 ≤ L := mul_nonneg (by norm_num) hlog
      have hLav : L ≤ (avg (i - 1) : ℝ) := hM i hge
      have hcast : (next : ℚ) - (p i : ℚ) = (D : ℚ) := by
        rw [← hnext, Nat.cast_add, add_sub_cancel_left]
      have hexR : (avg (i - 1) : ℝ) < (D : ℝ) := by
        exact_mod_cast (show avg (i - 1) < (D : ℚ) by simpa [hcast] using hex)
      have hLD : L < (D : ℝ) := lt_of_le_of_lt hLav hexR
      have hFD : ⌊L⌋₊ < D := (Nat.floor_lt hL0).mpr hLD
      have hFnext : p i + ⌊L⌋₊ < next := by
        rw [← hnext]
        exact Nat.add_lt_add_left hFD _
      have hf0 : f i = 0 := by
        rw [Nat.sub_eq_zero_iff_le]
        show Nat.count Nat.Prime (p i + ⌊L⌋₊ + 1) ≤ Nat.count Nat.Prime (p i + 1)
        rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
        refine card_le_card ?_
        intro a ha
        simp only [mem_filter, mem_range] at ha ⊢
        obtain ⟨ha_lt, ha_p⟩ := ha
        have ha_le : a ≤ p i + ⌊L⌋₊ := by omega
        have ha_lt_next : a < next := lt_of_le_of_lt ha_le hFnext
        have ha_idx : a < Nat.nth Nat.Prime ((i - 2) + 1) := by
          simpa [next, show i - 2 + 1 = i - 1 by omega] using ha_lt_next
        have ha_le_p : a ≤ p i := Nat.le_nth_of_lt_nth_succ ha_idx ha_p
        exact ⟨Nat.lt_succ_of_le ha_le_p, ha_p⟩
      exact mem_union_right _ (mem_filter.mpr ⟨hiI, hf0⟩)
  have hsmall : small.card ≤ M := by
    have hrange : small ⊆ range M := by
      intro i hi
      exact mem_range.mpr (mem_filter.mp hi).2
    exact (card_le_card hrange).trans (by simp)
  calc
    exceed.card ≤ (small ∪ zero).card := card_le_card hsub
    _ ≤ small.card + zero.card := card_union_le _ _
    _ ≤ M + zero.card := Nat.add_le_add_right hsmall _
