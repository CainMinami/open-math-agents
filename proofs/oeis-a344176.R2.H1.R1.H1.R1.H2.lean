import OMAReductions.R_oeis_a344176_R2_H1_R1_H1_R1
import Mathlib

/-! Cover the test values by large successors, blocked omissions and off-prime arrivals. -/

open Finset OMA.S_oeis_a344176

theorem OMA.solution : OMA.R_oeis_a344176_R2_H1_R1_H1_R1.H2 := by
  intro A ha n p r hn ho hp hl hd _ hr hrn hra hb
  let C := (p + 2) / 3
  let Y := (range C).image (fun j => r * (p - 2*j))
  let U := (Icc 4 n).filter (fun i => A i % 2 = 1 ∧ p ≤ A i ∧ r ∣ A (i-2))
  let B := (Y \ ((Icc 4 n).image A)).filter fun y => ¬ Nat.Coprime y (A (n-1))
  let E := Y ∩ (((Icc 4 n).filter fun i => ¬ r ∣ A (i-2)).image A)
  have hro := OMA.R_oeis_a344176_R2_H1_R1.odd_divisor hr hrn ho
  have hr3 : 3 ≤ r := by
    have := Nat.odd_iff.mp hro
    have := hr.two_le
    omega
  have hpr := (Nat.coprime_primes hp hr).mpr (by omega)
  have hle := Nat.le_of_dvd (show 0 < A n by omega) (hpr.mul_dvd_of_dvd_of_dvd hd hrn)
  have hcard : Y.card = C := by
    unfold Y
    rw [card_image_iff.mpr, card_range]
    intro i hi j hj heq
    have he := Nat.mul_left_cancel hr.pos heq
    have hi' : i < (p+2)/3 := mem_range.mp hi
    have hj' : j < (p+2)/3 := mem_range.mp hj
    omega
  have cover : Y ⊆ (U.image A ∪ B) ∪ E := by
    intro y hy
    obtain ⟨j, hj, eq⟩ := mem_image.mp hy
    have hj' : j < (p+2)/3 := mem_range.mp hj
    have hodd : y % 2 = 1 := by
      rw [← eq]
      apply Nat.odd_iff.mp
      apply hro.mul
      have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      rw [Nat.odd_iff]
      omega
    have hpy : p ≤ y := by
      rw [← eq]
      exact le_trans (by omega : p ≤ 3 * (p - 2*j)) (Nat.mul_le_mul_right _ hr3)
    have hya : y ≤ A n := by
      rw [← eq, mul_comm]
      exact (Nat.mul_le_mul_right r (Nat.sub_le _ _)).trans hle
    by_cases hseen : y ∈ (Icc 4 n).image A
    · obtain ⟨i, hi, hei⟩ := mem_image.mp hseen
      by_cases hdv : r ∣ A (i-2)
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_image.mpr
          ⟨i, mem_filter.mpr ⟨hi, by rw [hei]; exact ⟨hodd, hpy, hdv⟩⟩, hei⟩))))
      · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hy, mem_image.mpr
          ⟨i, mem_filter.mpr ⟨hi, hdv⟩, hei⟩⟩))
    have hyne : A n ≠ y := fun e => hseen (mem_image.mpr ⟨n, mem_Icc.mpr ⟨hn, le_rfl⟩, e⟩)
    apply mem_union.mpr
    left
    apply mem_union.mpr
    right
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy, hseen⟩, fun hc => hyne (le_antisymm ?_ hya)⟩
    have least := ha.2.2.2 n hn
    apply least.2
    refine ⟨?_, ?_, hc, ?_⟩
    · intro i hi hin hei
      by_cases hi4 : 4 ≤ i
      · exact hseen (mem_image.mpr ⟨i, mem_Icc.mpr ⟨hi4, hin.le⟩, hei⟩)
      have hsmall : A i = i := by
        interval_cases i <;> simp [ha.1, ha.2.1, ha.2.2.1]
      omega
    · have hdiv : r ∣ y := ⟨p - 2*j, eq.symm⟩
      exact hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
        (Nat.dvd_gcd hdiv hra))
    · rw [hodd.trans ho.symm]
      exact least.1.2.2.2
  have hsize := (card_le_card cover).trans (card_union_le _ _)
  have hu := card_union_le (U.image A) B
  have hi : (U.image A).card ≤ U.card := card_image_le
  change C ≤ U.card + B.card + E.card
  omega
