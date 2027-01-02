import OMAStatements.S_mo_424394_c2

open Finset MvPolynomial OMA.S_mo_424394_c2
namespace Marking

/-- Choose two disjoint labelled blocks in either order. -/
lemma swapCount (n j k : ℕ) :
    n.choose j * (n-j).choose k = n.choose k * (n-k).choose j := by
  have a := Nat.choose_mul (n := n) (Nat.le_add_right j k)
  have b := Nat.choose_mul (n := n) (Nat.le_add_left k j)
  rw [Nat.add_sub_cancel_left] at a
  rw [Nat.add_sub_cancel] at b
  have h := Nat.choose_symm (Nat.le_add_right j k)
  rw [Nat.add_sub_cancel_left] at h
  rw [← a, ← b, h]

lemma removeMark (k i r n : ℕ) (hi : i ≤ r) :
    marked k i r n = (n.choose k : R) * ordered r (n-k) := by
  induction i generalizing n r with
  | zero => rw [marked]
  | succ i ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [marked, ordered, prepend, prepend, Finset.mul_sum]
      have extSum : (∑ j ∈ range (n-k+1), (n.choose k : R) *
          ((↑((n-k).choose j) : R) * block j * ordered r (n-k-j))) =
          ∑ j ∈ range (n+1), (n.choose k : R) *
          ((↑((n-k).choose j) : R) * block j * ordered r (n-k-j)) := by
        apply sum_subset (range_mono (by omega))
        intro j _ hj
        simp only [mem_range] at hj
        simp [Nat.choose_eq_zero_of_lt (show n-k < j by omega)]
      rw [extSum]
      apply sum_congr rfl
      intro j _
      rw [ih r (n-j) (by omega), show n-j-k = n-k-j by omega]
      have h : (n.choose j : R) * ((n-j).choose k : R) =
          (n.choose k : R) * ((n-k).choose j : R) := by
        exact_mod_cast swapCount n j k
      linear_combination block j * ordered r (n-k-j) * h

lemma splitLabels (n k r : ℕ) :
    (∑ S ∈ powersetCard k (range n), ordered r ((range n \ S).card)) =
    (n.choose k : R) * ordered r (n-k) := by
  trans ∑ _S ∈ powersetCard k (range n), ordered r (n-k)
  · apply sum_congr rfl
    intro S h
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp h
    rw [card_sdiff_of_subset hs, card_range, hc]
  · rw [sum_const, card_powersetCard, card_range, nsmul_eq_mul]

lemma point (k j : ℕ) (hk : 1 ≤ k) :
    pderiv k (block j) = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst j
    simp [block, Nat.ne_of_gt hk, pderiv_X]
  · by_cases hj : j = 0
    · simp [block, hj, Ne.symm (Nat.ne_of_gt hk)]
    · simp [block, hj, pderiv_X, h]

lemma pointFirst (a : ℕ → R) (n k : ℕ) (hk : 1 ≤ k) :
    pderiv k (prepend a n) =
    prepend (fun m => pderiv k (a m)) n + (n.choose k : R) * a (n-k) := by
  simp only [prepend, map_sum, Derivation.leibniz, smul_eq_mul, Derivation.map_natCast,
    mul_zero, add_zero, point k _ hk, sum_add_distrib]
  congr 1
  rw [sum_eq_single k]
  · simp [mul_comm]
  · intro j _ hj
    simp [hj]
  · intro h
    simp only [mem_range] at h
    simp [Nat.choose_eq_zero_of_lt (show n < k by omega)]

lemma positions (n k r : ℕ) (hk : 1 ≤ k) :
    pderiv k (ordered (r+1) n) = ∑ i ∈ range (r+1), marked k i r n := by
  induction r generalizing n with
  | zero =>
    rw [ordered, pointFirst _ _ _ hk, sum_range_one, marked]
    have hz (m : ℕ) : pderiv k (ordered 0 m) = 0 := by
      rw [ordered]
      by_cases hm : m = 0 <;> simp [hm]
    simp [prepend, hz]
  | succ r ih =>
    rw [ordered, pointFirst _ _ _ hk, sum_range_succ', marked]
    congr 1
    simp only [prepend, ih, marked, Finset.mul_sum]
    rw [sum_comm]

lemma tooMany (r n : ℕ) (h : n < r) : ordered r n = 0 := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    rw [ordered, prepend]
    apply sum_eq_zero
    intro j hjn
    simp only [mem_range] at hjn
    by_cases hj : j = 0
    · simp [hj, block]
    · rw [ih (n-j) (by omega), mul_zero]

end Marking

open Marking

theorem OMA.solution : type_of% @OMA.S_mo_424394_c2.main := by
  intro n k hk
  refine ⟨fun r => positions n k r hk, ?_, ?_⟩
  · intro r i hi
    rw [removeMark k i r n hi, splitLabels]
  have cancel (r : ℕ) :
      (C ((-1 : ℚ)^r / (r+1 : ℚ)) : R) * ↑(r+1 : ℕ) = (-1 : R)^r := by
    have h : (r : ℚ) + 1 ≠ 0 := by positivity
    rw [← C_eq_coe_nat, ← map_mul, Nat.cast_add, Nat.cast_one,
      div_mul_cancel₀ _ h, map_pow, map_neg, map_one]
  unfold cum
  rw [map_sum]
  trans ∑ r ∈ range n, (n.choose k : R) * ((-1 : R)^r * ordered r (n-k))
  · apply sum_congr rfl
    intro r _
    have markedSum : (∑ i ∈ range (r+1), marked k i r n) =
        (↑(r+1 : ℕ) : R) * ((n.choose k : R) * ordered r (n-k)) := by
      rw [← nsmul_eq_mul, ← card_range (r+1), ← sum_const, card_range]
      apply sum_congr rfl
      intro i hi
      exact removeMark k i r n (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
      positions n k r hk, markedSum, ← mul_assoc, cancel]
    ring
  · rw [p, Finset.mul_sum]
    by_cases hn : n = 0
    · simp [hn, Nat.choose_eq_zero_of_lt (show 0 < k by omega)]
    · symm
      apply sum_subset (range_mono (by omega))
      intro r _ hr
      simp only [mem_range] at hr
      rw [tooMany r (n-k) (by omega), mul_zero, mul_zero]
