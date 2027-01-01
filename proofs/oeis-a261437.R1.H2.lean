import OMAReductions.R_oeis_a261437_R1

-- The progression suggested in the parent reduction by @thatoneguy006.
theorem OMA.solution : OMA.R_oeis_a261437_R1.H2 := by
  intro n hn r hr B
  let t := |B| + |r| + 1
  let s := r + n * t
  have hn' : (1 : ℤ) ≤ n := by omega
  have ht : 0 ≤ t := by unfold t; positivity
  have h := le_mul_of_one_le_left ht hn'
  have hb : max B 0 < s := by
    have := le_abs_self B
    have := neg_le_abs r
    have := abs_nonneg B
    unfold s
    unfold t at *
    omega
  have hs : 0 < s := by omega
  have he : (↑(n * (s.toNat+1)) : ℤ) = n * (s+1) := by
    push_cast
    rw [Int.toNat_of_nonneg hs.le]
  refine ⟨n*(s.toNat+1), s, by positivity, hs, by omega, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact lt_of_lt_of_le (by omega : s < s+1) (le_mul_of_one_le_left (by omega) hn')
  · rw [he, ← Int.isCoprime_iff_gcd_eq_one]
    apply IsCoprime.mul_left
    · obtain ⟨u,v,hu⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hr
      refine ⟨u-v*t,v,?_⟩
      unfold s
      linear_combination hu
    · exact ⟨1,-1,by ring⟩
  · rw [he]; exact dvd_mul_right _ _
  · exact ⟨t,by unfold s; ring⟩

