import OMAStatements.S_oeis_a283590

namespace OMA.S_oeis_a283590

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

lemma vals : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 101 ∧ a 3 = 111 ∧ a 4 = 1111 := by
  simp only [a,key]
  decide +kernel


-- The origin is the only dark cell after the third step.
lemma row (n : ℕ) (h : 3 ≤ n) : a n = ∑ i ∈ Finset.range n, 10 ^ i := by
  have phase : ix n = 3 := by simp [ix, not_lt_of_ge h]
  have lit (k : ℕ) : state n (((k + 1 : ℕ) : ℤ), 0) = true := by
    rw [key, phase]
    change decide (((k + 1 : ℕ) : ℤ).natAbs + (0 : ℤ).natAbs ≠ 0) = true
    exact decide_eq_true (by omega)
  have dark : state n (0, 0) = false := by simp [key, phase, picture]
  rw [a, Finset.sum_range_succ']
  simp only [lit, Nat.cast_zero, dark, if_true, Bool.false_eq_true, if_false, add_zero]
  rw [← Finset.sum_range_reflect (fun i => (10 : ℕ) ^ i) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  omega

lemma closed (n : ℕ) (h : 3 ≤ n) : (a n : ℚ) = (10 ^ n - 1) / 9 := by
  rw [row n h]
  push_cast
  rw [geom_sum_eq (by norm_num : (10 : ℚ) ≠ 1)]
  norm_num

lemma recQ (n : ℕ) (h : 5 ≤ n) : (a n : ℚ) = 11 * a (n - 1) - 10 * a (n - 2) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  simp (disch := omega) [closed,pow_add]
  ring

end OMA.S_oeis_a283590

open OMA.S_oeis_a283590 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a283590.main := by
  refine ⟨?_, closed, ?_⟩
  · rw [A,eq_mul_inv_iff_mul_eq (by simp),
      show (((1 - X) * (1 - 10 * X)) : ℚ⟦X⟧) = 1-11*X+10*X^2 by ring]
    ext (_|_|_|_|_|m) <;>
      simp [vals,mul_add,mul_sub,← mul_assoc,coeff_mul_X_pow',coeff_one,← map_ofNat C] <;> norm_num
    have h := recQ (m+5) (by omega)
    simp [Nat.add_assoc] at h ⊢
    linarith only [h]
  · intro n h
    qify
    exact recQ n h
