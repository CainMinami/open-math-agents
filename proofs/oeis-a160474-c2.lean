import OMAStatements.S_oeis_a160474_c2

open Polynomial OMA.S_oeis_a160474_c2

namespace ZetaTriangle

private theorem central_succ (r : ℕ) :
    central (r + 1) = central r * (X - C (((r + 1 : ℕ) : ℚ) ^ 2)) := by
  simp only [central, Finset.prod_range_succ]

private theorem shape (r : ℕ) :
    (central r).Monic ∧ (central r).natDegree = r := by
  induction r with
  | zero => simp [central]
  | succ r ih =>
    rw [central_succ]
    have h := monic_X_sub_C (((r + 1 : ℕ) : ℚ) ^ 2)
    exact ⟨ih.1.mul h, by rw [natDegree_mul ih.1.ne_zero h.ne_zero,
      ih.2, natDegree_X_sub_C]⟩

private theorem vanish (r k : ℕ) (h : r < k) : (central r).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [(shape r).2]; exact h)

private theorem diagonal (r : ℕ) : correction r (r + 1) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [vanish r _ (by omega), zero_mul]

private theorem last_entry (r : ℕ) : correction r r = -(1 / 6) := by
  have ht := (shape r).1.coeff_natDegree
  rw [(shape r).2] at ht
  unfold correction
  rw [Finset.sum_eq_single 0]
  · norm_num [ht, negativeOdd, _root_.bernoulli_two]
  · intro j _ hj
    rw [vanish r _ (by omega), zero_mul]
  · simp

private theorem lcm_positive {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    0 < rationalLcm x y := by
  have ax := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx.ne')
  have ay := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hy.ne')
  unfold rationalLcm
  apply div_pos
  · exact_mod_cast Nat.lcm_pos (Nat.mul_pos ax y.den_pos) (Nat.mul_pos ay x.den_pos)
  · exact_mod_cast Nat.mul_pos x.den_pos y.den_pos

private theorem row_pos : ∀ r, 0 < rowDenominator r
  | 0 => by simp [rowDenominator]
  | 1 => by
    rw [rowDenominator]
    exact_mod_cast (constantInput 1).den_pos
  | r + 2 => by
    rw [rowDenominator]
    apply lcm_positive
    · exact mul_pos (row_pos (r + 1)) (by positivity)
    · exact_mod_cast (constantInput (r + 2)).den_pos

private theorem scale_pos (r : ℕ) : 0 < scale r := by
  unfold scale
  have h := row_pos r
  have hf := Nat.factorial_pos (2 * r + 1)
  positivity

private theorem edge_value (r : ℕ) : edge (r + 1) = scale r / 6 := by
  simp only [edge, zeta, Nat.add_sub_cancel, last_entry, mul_neg, abs_neg,
    mul_one_div, abs_of_pos (div_pos (scale_pos r) (by norm_num : (0 : ℚ) < 6))]

private theorem shift (r m : ℕ) :
    correction (r + 1) (m + 1) =
      correction r m - ((r + 1 : ℕ) : ℚ) ^ 2 * correction r (m + 1) := by
  unfold correction
  rw [Finset.sum_range_succ, vanish (r + 1) (m + 1 + (r + 1)) (by omega),
    zero_mul, add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [central_succ, mul_sub, coeff_sub, coeff_mul_C, Nat.add_right_comm m 1 j,
    coeff_mul_X]
  ring

end ZetaTriangle

open ZetaTriangle

theorem OMA.solution : type_of% @OMA.S_oeis_a160474_c2.main := by
  constructor
  · rintro (_ | r) hn
    · omega
    simp only [zeta, Nat.add_sub_cancel, diagonal, mul_zero, last_entry, true_and]
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
    unfold scale
    ring
  · rintro (_ | _ | r) (_ | m) hn hm <;> try omega
    simp only [zl, edge_value, zeta, Nat.add_sub_cancel, shift]
    have h := (scale_pos r).ne'
    field_simp

