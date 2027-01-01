import OMAReductions.R_Erdos32_erdos_32_R2_H2_R1_H2_R3

/-! ExactCI-verified proof of the dyadic-shell extraction step H2 for the R3 reduction. -/

-- Credit: @Qwert-ly

open Finset
open scoped Classical

private theorem dyadicLogBound (k : ℕ) (hk : 1 ≤ k) :
    Real.log (↑(2 ^ (k + 1) : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htwo : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  calc
    _ ≤ (↑(k + 1) : ℝ) * 1 := mul_le_mul_of_nonneg_left htwo (by positivity)
    _ ≤ 2 * (k : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hk']

private theorem pairCountBound {d M k : ℕ} {C L : ℝ}
    (hL : 0 ≤ L) (hlog : L ≤ 2 * (k : ℝ))
    (hd : (d : ℝ) ≤ C * L ^ (3 / 4 : ℝ))
    (hlarge : 8 * (M : ℝ) ^ 2 * C ^ 4 ≤ k) :
    M * d ^ 2 ≤ k ^ 2 := by
  have hr : (L ^ (3 / 4 : ℝ)) ^ 4 = L ^ 3 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hL,
      show (3 / 4 : ℝ) * ↑(4 : ℕ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]
  have hd4 : (d : ℝ) ^ 4 ≤ 8 * C ^ 4 * (k : ℝ) ^ 3 := by
    calc
      _ ≤ (C * L ^ (3 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg d) hd 4
      _ = C ^ 4 * L ^ 3 := by rw [mul_pow, hr]
      _ ≤ C ^ 4 * (2 * (k : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hlog 3) (by positivity)
      _ = 8 * C ^ 4 * (k : ℝ) ^ 3 := by ring
  have hsq : ((M : ℝ) * (d : ℝ) ^ 2) ^ 2 ≤ ((k : ℝ) ^ 2) ^ 2 := by
    calc
      _ = (M : ℝ) ^ 2 * (d : ℝ) ^ 4 := by ring
      _ ≤ (M : ℝ) ^ 2 * (8 * C ^ 4 * (k : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hd4 (sq_nonneg _)
      _ = (8 * (M : ℝ) ^ 2 * C ^ 4) * (k : ℝ) ^ 3 := by ring
      _ ≤ (k : ℝ) * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ = ((k : ℝ) ^ 2) ^ 2 := by ring
  have hle : (M : ℝ) * (d : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
    le_of_sq_le_sq hsq (sq_nonneg _)
  exact_mod_cast hle

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R2_H2_R1_H2_R3.H2 := by
  intro B hzero hB
  let F (N : ℕ) := (Icc 1 N).filter (· ∈ B)
  let P (N : ℕ) := (F N ×ˢ F N).image (fun p => p.1 + p.2)
  let S (j : ℕ) := (P (2 ^ (j + 1))).filter (fun a => 2 ^ j ≤ a ∧ a < 2 ^ (j + 1))
  have bounds : ∀ j : ℕ, ∀ a ∈ S j, 2 ^ j ≤ a ∧ a < 2 ^ (j + 1) := by
    intro j a ha
    exact (mem_filter.mp ha).2
  refine ⟨S, bounds, ?_, ?_⟩
  · rintro a ⟨x, hx, y, hy, rfl⟩
    have pos : ∀ b ∈ B, 1 ≤ b := by
      intro b hb
      exact Nat.pos_of_ne_zero (fun h => hzero (h ▸ hb))
    have hx1 := pos x hx
    have hy1 := pos y hy
    have ha : 0 < x + y := by omega
    let j := Nat.log 2 (x + y)
    have hlo : 2 ^ j ≤ x + y := Nat.pow_log_le_self 2 ha.ne'
    have hhi : x + y < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hxF : x ∈ F (2 ^ (j + 1)) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hx1, by omega⟩, hx⟩
    have hyF : y ∈ F (2 ^ (j + 1)) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hy1, by omega⟩, hy⟩
    refine ⟨j, mem_filter.mpr ⟨?_, hlo, hhi⟩⟩
    exact mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hxF, hyF⟩, rfl⟩
  · have hF : Monotone F := by
      intro m n hmn x hx
      obtain ⟨hxI, hxB⟩ := mem_filter.mp hx
      obtain ⟨hx1, hxm⟩ := mem_Icc.mp hxI
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hx1, hxm.trans hmn⟩, hxB⟩
    have hP : Monotone P := by
      intro m n hmn a ha
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      exact mem_image.mpr ⟨p, mem_product.mpr ⟨hF hmn hx, hF hmn hy⟩, rfl⟩
    have sep : ∀ {i j : ℕ}, i < j → Disjoint (S i) (S j) := by
      intro i j hij
      refine Finset.disjoint_left.mpr ?_
      intro a hi hj
      have hpow : 2 ^ (i + 1) ≤ 2 ^ j :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
      exact (bounds i a hi).2.not_ge (hpow.trans (bounds j a hj).1)
    have hcard (k : ℕ) : (∑ j ∈ range (k + 1), (S j).card) ≤ (F (2 ^ (k + 1))).card ^ 2 := by
      have hdisj : (↑(range (k + 1)) : Set ℕ).PairwiseDisjoint S := by
        intro i _ j _ hij
        rcases lt_or_gt_of_ne hij with h | h
        · exact sep h
        · exact (sep h).symm
      have hsub : (range (k + 1)).biUnion S ⊆ P (2 ^ (k + 1)) := by
        intro a ha
        obtain ⟨j, hj, hja⟩ := mem_biUnion.mp ha
        have hjk : j + 1 ≤ k + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
        exact hP (Nat.pow_le_pow_right (by decide : 0 < 2) hjk) (mem_filter.mp hja).1
      calc
        _ = ((range (k + 1)).biUnion S).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (P (2 ^ (k + 1))).card := Finset.card_le_card hsub
        _ ≤ (F (2 ^ (k + 1)) ×ˢ F (2 ^ (k + 1))).card := Finset.card_image_le
        _ = (F (2 ^ (k + 1))).card ^ 2 := by rw [Finset.card_product, sq]
    obtain ⟨C, _, hC⟩ := hB (1 / 4) (by norm_num)
    intro M _
    obtain ⟨K, hK⟩ := exists_nat_gt (8 * (M : ℝ) ^ 2 * C ^ 4)
    refine ⟨max 1 K, ?_⟩
    intro k hk
    obtain ⟨hk1, hkK⟩ := max_le_iff.mp hk
    have hN : 1 ≤ 2 ^ (k + 1) := Nat.two_pow_pos _
    have hd := hC _ hN
    rw [show (1 / 2 + 1 / 4 : ℝ) = 3 / 4 by norm_num] at hd
    refine (Nat.mul_le_mul_left M (hcard k)).trans ?_
    refine pairCountBound ?_ (dyadicLogBound k hk1) hd ?_
    · exact Real.log_nonneg (by exact_mod_cast hN)
    · exact hK.le.trans (by exact_mod_cast hkK)
