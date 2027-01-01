import OMAReductions.R_wp_newman_s_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @Qwert-ly

open Finset

private def removeCopies {n d m : ℕ} (hd : 0 < d) (hm : m * d ≤ n) :
    {p : Nat.Partition n // m ≤ p.parts.count d} ≃ Nat.Partition (n - m * d) where
  toFun p := by
    refine ⟨p.1.parts - Multiset.replicate m d, ?_, ?_⟩
    · intro _ hi
      exact p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
    · have hs := congrArg Multiset.sum
        (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp p.2))
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.1.parts_sum] at hs
      exact Nat.eq_sub_of_add_eq hs
  invFun q := by
    refine ⟨⟨q.parts + Multiset.replicate m d, ?_, ?_⟩, ?_⟩
    · intro i hi
      rcases Multiset.mem_add.mp hi with h | h
      · exact q.parts_pos h
      · rw [Multiset.eq_of_mem_replicate h]
        exact hd
    · rw [Multiset.sum_add, q.parts_sum, Multiset.sum_replicate, smul_eq_mul,
        Nat.sub_add_cancel hm]
    · exact Multiset.le_count_iff_replicate_le.mpr (Multiset.le_add_left _ _)
  left_inv p := Subtype.ext <| Nat.Partition.ext <|
    Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp p.2)
  right_inv _ := Nat.Partition.ext Multiset.add_sub_cancel_right

-- Count each copy of d once, indexed by its position among the equal parts.
private theorem sumCopies {n : ℕ} (p : Nat.Partition n) :
    (∑ d ∈ Icc 1 n, ∑ m ∈ Icc 1 (n / d), if m ≤ p.parts.count d then d else 0) = n := by
  have hs : (∑ d ∈ Icc 1 n, p.parts.count d * d) = n :=
    (mem_finsuppAntidiag.mp p.toFinsuppAntidiag_mem_finsuppAntidiag).1
  refine Eq.trans (sum_congr rfl ?_) hs
  intro d hd
  have hle : p.parts.count d ≤ n / d := by
    apply (Nat.le_div_iff_mul_le (mem_Icc.mp hd).1).mpr
    exact (single_le_sum (f := fun i => p.parts.count i * i)
      (fun _ _ => Nat.zero_le _) hd).trans_eq hs
  have hf : (Icc 1 (n / d)).filter (fun m => m ≤ p.parts.count d) =
      Icc 1 (p.parts.count d) := by
    ext m
    rw [mem_filter, mem_Icc, mem_Icc]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hle⟩, h.2⟩⟩
  rw [← sum_filter, hf, sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]

-- The total weight j of the removed copies determines their number m = j / d.
private theorem sumByDivisor (n : ℕ) :
    (∑ d ∈ Icc 1 n, ∑ m ∈ Icc 1 (n / d), d * Fintype.card (Nat.Partition (n - m * d))) =
      ∑ j ∈ Icc 1 n, ∑ d ∈ j.divisors, d * Fintype.card (Nat.Partition (n - j)) := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun a => ⟨a.2 * a.1, a.1⟩) (fun b => ⟨b.2, b.1 / b.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d, m⟩ h
    obtain ⟨hd, hm⟩ := mem_sigma.mp h
    have hd' : 0 < d := (mem_Icc.mp hd).1
    have hj : 0 < m * d := Nat.mul_pos (mem_Icc.mp hm).1 hd'
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hj, (Nat.le_div_iff_mul_le hd').mp (mem_Icc.mp hm).2⟩,
      Nat.mem_divisors.mpr ⟨Nat.dvd_mul_left d m, hj.ne'⟩⟩
  · rintro ⟨j, d⟩ h
    obtain ⟨hj, hd⟩ := mem_sigma.mp h
    have hjn : j ≤ n := (mem_Icc.mp hj).2
    have hd' : 0 < d := Nat.pos_of_mem_divisors hd
    have hdj : d ≤ j := Nat.divisor_le hd
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd', hdj.trans hjn⟩,
      mem_Icc.mpr ⟨Nat.div_pos hdj hd', Nat.div_le_div_right hjn⟩⟩
  · rintro ⟨d, m⟩ h
    have hd : 0 < d := (mem_Icc.mp (mem_sigma.mp h).1).1
    change (⟨d, m * d / d⟩ : Σ _ : ℕ, ℕ) = ⟨d, m⟩
    rw [Nat.mul_div_cancel _ hd]
  · rintro ⟨j, d⟩ h
    have hd : d ∣ j := (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
    change (⟨j / d * d, d⟩ : Σ _ : ℕ, ℕ) = ⟨j, d⟩
    rw [Nat.div_mul_cancel hd]

theorem OMA.solution : OMA.R_wp_newman_s_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n
  calc
    n * Fintype.card (Nat.Partition n) = ∑ _p : Nat.Partition n, n := by
      rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    _ = ∑ p : Nat.Partition n, ∑ d ∈ Icc 1 n, ∑ m ∈ Icc 1 (n / d),
        if m ≤ p.parts.count d then d else 0 :=
      sum_congr rfl fun p _ => (sumCopies p).symm
    _ = ∑ d ∈ Icc 1 n, ∑ m ∈ Icc 1 (n / d),
        d * Fintype.card (Nat.Partition (n - m * d)) := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro d hd
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro m hm
      have hd' : 0 < d := (mem_Icc.mp hd).1
      have hmd := (Nat.le_div_iff_mul_le hd').mp (mem_Icc.mp hm).2
      rw [← sum_filter, sum_const, smul_eq_mul, ← Fintype.card_subtype,
        Fintype.card_congr (removeCopies hd' hmd), mul_comm]
    _ = ∑ j ∈ Icc 1 n, (∑ d ∈ j.divisors, d) * Fintype.card (Nat.Partition (n - j)) := by
      rw [sumByDivisor]
      exact sum_congr rfl fun _ _ => (sum_mul ..).symm
