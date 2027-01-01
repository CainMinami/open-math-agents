import OMAStatements.S_oeis_a129366_c2

open OMA.S_oeis_a129366_c2

private def C (m : ℕ) : ℚ := catalan m

private lemma stepC (m : ℕ) :
    ((m : ℚ)+2)*C (m+1) = (4*(m : ℚ)+2)*C m := by
  have h := Nat.succ_mul_centralBinom_succ m
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  have e := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at e
  unfold C
  apply mul_left_cancel₀ (show (m : ℚ)+1 ≠ 0 by positivity)
  linear_combination e

private def B (m : ℕ) : ℚ := if m % 2 = 0 then C (m/2) else 0

private lemma stepB (m : ℕ) :
    ((m : ℚ)+4)*B (m+2) = (4*(m : ℚ)+4)*B m := by
  unfold B
  rw [show (m+2)%2 = m%2 by omega, show (m+2)/2 = m/2+1 by omega]
  split
  · have e : (m : ℚ) = 2 * ((m/2 : ℕ) : ℚ) := by exact_mod_cast (show m = 2*(m/2) by omega)
    rw [e]
    linear_combination 2 * stepC (m/2)
  · ring

private lemma diffA (m : ℕ) : a (m+1) - a m = C (m+1) - B m := by
  unfold a B C
  rw [Finset.sum_range_succ _ (m+1)]
  split
  · rw [show (m+1+1)/2 = m/2+1 by omega, show (m+1)/2 = m/2 by omega,
        Finset.sum_range_succ _ (m/2)]
    ring
  · rw [show (m+1+1)/2 = (m+1)/2 by omega]
    ring

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a129366_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 6 m]
  dsimp only
  simp only [show m+6-1 = m+5 by omega, show m+6-2 = m+4 by omega,
    show m+6-3 = m+3 by omega, show m+6-4 = m+2 by omega,
    show m+6-5 = m+1 by omega, Nat.add_sub_cancel]
  push_cast
  have diffA0 := diffA (m+5)
  have diffA1 := diffA (m+4)
  have diffA2 := diffA (m+3)
  have diffA3 := diffA (m+2)
  have diffA4 := diffA (m+1)
  have diffA5 := diffA m
  have stepC0 := stepC (m+5)
  push_cast at stepC0
  have stepC1 := stepC (m+4)
  push_cast at stepC1
  have stepC2 := stepC (m+3)
  push_cast at stepC2
  have stepC3 := stepC (m+2)
  push_cast at stepC3
  have stepC4 := stepC (m+1)
  push_cast at stepC4
  have stepB0 := stepB (m+3)
  push_cast at stepB0
  have stepB1 := stepB (m+2)
  push_cast at stepB1
  have stepB2 := stepB (m+1)
  push_cast at stepB2
  have stepB3 := stepB m
  linear_combination
    (2*((m : ℚ)+6)*(((m : ℚ)+6) + 1)*(6*((m : ℚ)+6) - 77)) * diffA0 +
    (6*((m : ℚ)+6)*(((m : ℚ)+6) - 1)*(4*((m : ℚ)+6) + 63)) * diffA1 +
    (4*(9*((m : ℚ)+6)^3 - 161*((m : ℚ)+6)^2 + 952*((m : ℚ)+6) - 942)) * diffA2 +
    (-8*(198*((m : ℚ)+6)^3 - 1604*((m : ℚ)+6)^2 + 4438*((m : ℚ)+6) - 4257)) * diffA3 +
    (-48*(((m : ℚ)+6) - 4)*(7*((m : ℚ)+6)^2 - 106*((m : ℚ)+6) + 314)) * diffA4 +
    (32*(((m : ℚ)+6) - 5)*(2*((m : ℚ)+6) - 9)*(93*((m : ℚ)+6) - 268)) * diffA5 +
    (2*((m : ℚ)+6)*(6*((m : ℚ)+6) - 77)) * stepC0 +
    (2*(36*((m : ℚ)+6)^2 - 143*((m : ℚ)+6) - 35)) * stepC1 +
    (12*(27*((m : ℚ)+6)^2 - 158*((m : ℚ)+6) + 279)) * stepC2 +
    (-8*(36*((m : ℚ)+6)^2 - 179*((m : ℚ)+6) + 36)) * stepC3 +
    (-16*(((m : ℚ)+6) - 5)*(93*((m : ℚ)+6) - 268)) * stepC4 +
    (-2*((m : ℚ)+6)*(6*((m : ℚ)+6) - 77)) * stepB0 +
    (-6*(((m : ℚ)+6) - 1)*(4*((m : ℚ)+6) + 63)) * stepB1 +
    (-12*(7*((m : ℚ)+6)^2 - 106*((m : ℚ)+6) + 314)) * stepB2 +
    (8*(2*((m : ℚ)+6) - 9)*(93*((m : ℚ)+6) - 268)) * stepB3
