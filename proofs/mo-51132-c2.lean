import OMAStatements.S_mo_51132_c2

section
open OMA.S_mo_51132_c2 hiding fwdDiff
open Finset Polynomial

private theorem rect (N P Q R : ℕ) (hq : 0 < Q) (hr : R < Q) (a b : ℕ → ℕ) :
    (∑ i ∈ range (N+1), a i * ∑ j ∈ range ((i*P+R)/Q), b j) +
    (∑ j ∈ range ((N*P+R)/Q), b j * ∑ i ∈ range ((j*Q+(Q-1-R))/P), a (i+1)) =
    (∑ i ∈ range N, a (i+1)) * ∑ j ∈ range ((N*P+R)/Q), b j := by
  induction N with
  | zero => simp [Nat.div_eq_of_lt hr]
  | succ N ih =>
    have hm : (N*P+R)/Q ≤ ((N+1)*P+R)/Q := Nat.div_le_div_right (by gcongr; omega)
    have h : ∀ j ∈ Ico ((N*P+R)/Q) (((N+1)*P+R)/Q), (j*Q+(Q-1-R))/P = N := fun j hj => by
      rw [mem_Ico] at hj
      have h1 := (Nat.div_lt_iff_lt_mul hq).1 (Nat.lt_succ_of_le hj.1)
      have h2 := (Nat.le_div_iff_mul_le hq).1 hj.2
      simp only [Nat.succ_eq_add_one, add_one_mul] at h1 h2
      exact Nat.div_eq_of_lt_le (by omega) (by rw [add_one_mul]; omega)
    rw [sum_range_succ _ (N+1), sum_range_succ (fun i => a (i+1)), ← sum_range_add_sum_Ico b hm,
      ← sum_range_add_sum_Ico _ hm,
      sum_congr rfl fun j hj => congrArg (fun n => b j * ∑ i ∈ range n, a (i+1)) (h j hj), ← sum_mul]
    linear_combination ih

private theorem classicalSum (P Q : ℕ) (hp : 0 < P) (hq : 0 < Q) (hc : Nat.Coprime P Q) :
    2 * ∑ i ∈ range Q, i*P/Q = (P-1)*(Q-1) := by
  obtain ⟨q, rfl⟩ : ∃ q, Q = q+1 := ⟨Q-1, by omega⟩
  have key : ∀ i ∈ range q, (i+1)*P/(q+1) + (q-1-i+1)*P/(q+1) = P-1 := fun i hi => by
    have := mem_range.1 hi
    have hs : (i+1)*P + (q-1-i+1)*P = (q+1)*P := by rw [← add_mul]; congr 1; omega
    have := Nat.add_div_eq_of_le_mod_add_mod (Nat.le_mod_add_mod_of_dvd_add_of_not_dvd
      (hs ▸ dvd_mul_right _ _) fun hd => by
        have := Nat.le_of_dvd i.succ_pos (hc.symm.dvd_of_dvd_mul_right hd)
        omega) hq
    rw [hs, Nat.mul_div_cancel_left P hq] at this
    omega
  have := sum_congr rfl key
  rw [sum_add_distrib, sum_range_reflect (fun i => (i+1)*P/(q+1)), sum_const, card_range, smul_eq_mul] at this
  rw [sum_range_succ']
  simpa [two_mul, mul_comm] using this

private theorem reduction (N P Q R : ℕ) (hq : 0 < Q) :
    floorSum N P Q R =
      (P / Q) * (N * (N + 1) / 2) + (R / Q) * (N + 1) + floorSum N (P % Q) Q (R % Q) := by
  have h (i : ℕ) : (i*P+R)/Q = (P/Q)*i + R/Q + (i*(P%Q)+R%Q)/Q := by
    rw [← Nat.mul_add_div hq]
    congr 1
    conv_lhs => rw [← Nat.div_add_mod P Q, ← Nat.div_add_mod R Q]
    ring
  simp only [floorSum, h, sum_add_distrib]
  rw [← mul_sum, sum_range_id]
  simp [mul_comm]

private theorem recurrence (k l P Q N : ℕ) (hq : 0 < Q) :
    (fwdDiff Q)^[k+l] (fwdDiff 1 (floorSumPow k l P Q)) N =
      ((k+l).factorial : ℤ) * (Q : ℤ)^k * (P : ℤ)^l := by
  have hbase : fwdDiff 1 (floorSumPow k l P Q) =
      fun n => ((n+1 : ℕ) : ℤ)^k * ((((n+1)*P/Q : ℕ) : ℤ))^l := by
    funext n
    simp [fwdDiff, floorSumPow, sum_range_succ]
  rw [hbase]
  have lin (a b : ℤ) (m : ℕ) : ((C a*X+C b)^m).natDegree ≤ m ∧ ((C a*X+C b)^m).coeff m = a^m := by
    have h : (C a*X+C b).natDegree ≤ 1 := natDegree_linear_le
    exact ⟨by simpa using natDegree_pow_le_of_le m h, by simpa [-eq_intCast, coeff_C] using coeff_pow_of_natDegree_le (m := m) h⟩
  have top (p : ℤ[X]) (n : ℕ) (h : p.natDegree ≤ n) :
      (fwdDiff 1)^[n] p.eval 0 = n.factorial * p.coeff n := by
    rcases h.lt_or_eq with h | rfl
    · simp [fwdDiff_iter_eq_zero_of_degree_lt h, coeff_eq_zero_of_natDegree_lt h]
    · simp [fwdDiff_iter_degree_eq_factorial, mul_comm]
  obtain ⟨da, ca⟩ := lin Q (N+1 : ℕ) k
  obtain ⟨db, cb⟩ := lin P ((N+1)*P/Q : ℕ) l
  rw [mul_assoc, ← ca, ← cb, ← coeff_mul_add_eq_of_natDegree_le da db,
    ← top _ _ (natDegree_mul_le.trans (add_le_add da db))]
  simp only [fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  rw [show (N+t•Q+1)*P = (N+1)*P + Q*(t•P) by simp; ring, Nat.add_mul_div_left _ _ hq]
  simp; ring

theorem OMA.solution : type_of% @OMA.S_mo_51132_c2.main := by
  have hs (n : ℕ) : ∑ i ∈ range n, 2*(i+1) = n*(n+1) := by
    induction n <;> simp [sum_range_succ, *]; ring
  have ho (n : ℕ) : ∑ i ∈ range n, (2*i+1) = n^2 := by
    induction n <;> simp [sum_range_succ, *]; ring
  refine ⟨classicalSum, reduction, ?_, ?_, ?_, recurrence⟩ <;> intro N P Q R hq _ hr
  on_goal 1 => have h := rect N P Q R hq hr 1 1
  on_goal 2 => have h := rect N P Q R hq hr (2*·) 1
  on_goal 3 => have h := rect N P Q R hq hr 1 (2*·+1)
  all_goals
    simp only [Pi.one_apply, hs, ho] at h
    generalize (N*P+R)/Q = M at h ⊢
    cases M <;> simpa [floorSum, floorSum1, floorSum2, hs, ho, sq, mul_add, sum_add_distrib, add_mul, mul_assoc, ← mul_sum] using h

end
