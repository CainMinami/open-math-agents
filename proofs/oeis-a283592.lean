import OMAStatements.S_oeis_a283592

/-!
Robert Price introduced A283592, and Colin Barker conjectured the formulas.
Source: https://oeis.org/A283592
-/

namespace A283592Proof

open OMA.S_oeis_a283592 PowerSeries

def picture (i : ℕ) (p : ℤ × ℤ) : Bool :=
  let x := p.1.natAbs
  let y := p.2.natAbs
  let d := x + y
  if i = 0 then decide (p = (0, 0))
  else if i = 1 then decide (1 < d)
  else if i = 2 then decide (1 < x ∨ 1 < y ∨ d = 0)
  else decide (d ≠ 0)

def ix (t : ℕ) : ℕ := if t < 3 then t else 3

lemma advance (k : ℕ) (hk : k ≤ 3) (x y : ℤ) :
    rule (picture k (x, y)) ((nbrs (x, y)).countP (picture k)) =
      picture (ix (k + 1)) (x, y) := by
  by_cases h : (-2 ≤ x ∧ x ≤ 2) ∧ -2 ≤ y ∧ y ≤ 2
  · have central : ∀ t ∈ Finset.range 4, ∀ u ∈ Finset.Icc (-2 : ℤ) 2, ∀ v ∈ Finset.Icc (-2 : ℤ) 2,
        rule (picture t (u, v)) ((nbrs (u, v)).countP (picture t)) =
          picture (ix (t + 1)) (u, v) := by decide +kernel
    exact central k (Finset.mem_range.mpr (by omega)) x (Finset.mem_Icc.mpr h.1) y (Finset.mem_Icc.mpr h.2)
  · have far (i : ℕ) (u v : ℤ) (hu : 1 < u.natAbs ∨ 1 < v.natAbs) :
        picture i (u, v) = decide (i ≠ 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [picture]
      split_ifs <;> simp only [decide_eq_true_eq, Prod.mk.injEq] <;> omega
    simp (disch := omega) only [nbrs, List.countP_cons, List.countP_nil, far]
    interval_cases k <;> decide

lemma key (t : ℕ) : state t = picture (ix t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext ⟨x, y⟩
    have e : ix (t + 1) = ix (ix t + 1) := by unfold ix; split_ifs <;> omega
    rw [state, ih, e]
    exact advance _ (by unfold ix; split_ifs <;> omega) x y

-- The origin is the only dark cell after the third step.
lemma row (n : ℕ) (h : 3 ≤ n) : a n = ∑ i ∈ Finset.range n, 2 ^ i := by
  have phase : ix n = 3 := by simp [ix, not_lt_of_ge h]
  have lit (k : ℕ) : state n (((k + 1 : ℕ) : ℤ), 0) = true := by
    rw [key, phase]
    change decide (((k + 1 : ℕ) : ℤ).natAbs + (0 : ℤ).natAbs ≠ 0) = true
    exact decide_eq_true (by omega)
  have dark : state n (0, 0) = false := by simp [key, phase, picture]
  rw [a, Finset.sum_range_succ']
  simp only [lit, Nat.cast_zero, dark, if_true, Bool.false_eq_true, if_false, add_zero]
  rw [← Finset.sum_range_reflect (fun i => (2 : ℕ) ^ i) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  omega

private theorem digit_formula (n : ℕ) (hn : 2 < n) : a n = b n := by
  rw [row n hn, b]
  have h := geom_sum_mul_add (1 : ℕ) n
  norm_num at h
  omega

private theorem closed_rat (n : ℕ) (hn : 2 < n) : (a n : ℚ) = 2 ^ n - 1 := by
  rw [digit_formula n hn, b, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  ring

private theorem recurrence_rat (n : ℕ) (hn : 4 < n) :
    (a n : ℚ) = 3 * a (n - 1) - 2 * a (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp (disch := omega) [closed_rat, pow_add]
  ring

end A283592Proof

open OMA.S_oeis_a283592 A283592Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a283592.main := by
  refine ⟨?_, closed_rat, digit_formula, fun n hn => by exact_mod_cast recurrence_rat n hn⟩
  rw [eq_mul_inv_iff_mul_eq (by simp), show ((1 - X) * (1 - 2 * X) : ℚ⟦X⟧) = 1 - 3 * X ^ 1 + 2 * X ^ 2 by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
    mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_C, coeff_one, A, coeff_mk]
  rcases Nat.lt_or_ge n 5 with hn | hn
  · have a₀ : a 0 = 1 := by decide
    have a₁ : a 1 = 0 := by decide
    have a₂ : a 2 = 5 := by decide
    have a₃ := closed_rat 3 (by decide)
    have a₄ := closed_rat 4 (by decide)
    interval_cases n <;> norm_num [a₀, a₁, a₂, a₃, a₄]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h := recurrence_rat (m + 5) (by omega)
    simp (disch := omega) only [Nat.reduceSubDiff, if_pos, if_neg] at h ⊢
    linear_combination h
