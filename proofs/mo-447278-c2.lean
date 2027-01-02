import OMAStatements.S_mo_447278_c2

namespace RowProof
open Finset Polynomial OMA.S_mo_447278_c2

private lemma histories (n k : ℕ) :
    Finite (History n k) ∧ Nat.card (History n k) = eulerian n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [History, eulerian] <;> infer_instance
  | succ n ih =>
    cases k with
    | zero => simpa [History, eulerian] using ih 0
    | succ k =>
      have := fun k => (ih k).1
      rw [History]
      exact ⟨inferInstance, by simp [Nat.card_sum, ih, eulerian, mul_comm]⟩

private def L (n : ℕ) := (range (n+1)).lcm fun j => j+1

private lemma divides (m n k : ℕ) (hn : n ≤ m) (hk : k ≤ n) :
    (n+1) * n.choose k ∣ L m := by
  induction k generalizing n with
  | zero =>
    rw [n.choose_zero_right, mul_one]
    exact dvd_lcm (f := (·+1)) (mem_range_succ_iff.2 hn)
  | succ k ih =>
    obtain _ | n := n
    · omega
    have a := Nat.mul_dvd_mul_left (n+2) (ih n (by omega) (by omega))
    have b := Nat.mul_dvd_mul_left (n+1-k) (ih (n+1) hn (by omega))
    rw [show (n+1-k) * ((n+1+1) * (n+1).choose k) = (n+2) * ((n+1) * n.choose k) by
      rw [Nat.add_one_mul_choose_eq n, mul_left_comm, mul_comm (n+1-k), ← Nat.choose_succ_right_eq]] at b
    apply Nat.dvd_of_mul_dvd_mul_left (k := k+1) (by omega)
    convert Nat.dvd_sub a b using 1
    · rw [Nat.add_one_mul_choose_eq n]; ring
    · rw [← Nat.sub_mul]; congr 1; omega

private lemma period (n : ℕ) : L n = (n+1) * (range (n+1)).lcm n.choose := by
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd fun j hj => (Dvd.intro_left _ (Nat.add_one_mul_choose_eq n j).symm).trans
      (Nat.mul_dvd_mul_left _ (dvd_lcm hj))
  · exact Nat.mul_dvd_of_dvd_div ((dvd_mul_right _ _).trans (divides n n 0 le_rfl n.zero_le))
      (Finset.lcm_dvd fun k hk => Nat.dvd_div_of_mul_dvd
        (divides n n k le_rfl (mem_range_succ_iff.1 hk)))

private noncomputable def P (n k : ℕ) : ℚ[X] := (ascPochhammer ℚ n).comp (X - C (k:ℚ))

private lemma linearTerm (n k : ℕ) (hk : k ≤ n) :
    (derivative (P (n+1) k)).eval 0 = (-1 : ℚ)^k * k.factorial * (n-k).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, P, add_assoc, ← ascPochhammer_mul, mul_comp, comp_assoc,
    ascPochhammer_succ_left ℚ m]
  simp [derivative_mul, eval_comp, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]

private lemma outside : ∀ n k, n < k → eulerian n k = 0
  | 0, _+1, _ => rfl
  | n+1, k+1, h => by simp [eulerian, outside n k (by omega), outside n (k+1) (by omega)]

private lemma collectRow (n : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ range (n+2), (eulerian (n+1) k : ℚ) * f k =
      ∑ k ∈ range (n+1), (eulerian n k : ℚ) *
        (((k : ℚ)+1) * f k + (n-k : ℚ) * f (k+1)) := by
  have h := sum_range_succ' (fun k => (eulerian n k : ℚ) * (((k:ℚ)+1) * f k)) (n+1)
  rw [sum_range_succ, outside n (n+1) (by omega), Nat.cast_zero, zero_mul, add_zero] at h
  simp only [mul_add, sum_add_distrib, h]
  rw [sum_range_succ', add_right_comm, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    simp [eulerian, Nat.cast_sub (mem_range_succ_iff.1 hk)]
    ring
  · simp [eulerian]

private lemma worpitzky (n : ℕ) (x : ℚ) :
    ∑ k ∈ range (n+1), (eulerian n k : ℚ) * (P n k).eval x = n.factorial * x^n := by
  induction n with
  | zero => simp [P, eulerian]
  | succ n ih =>
    rw [collectRow]
    trans (n+1)*x * ∑ k ∈ range (n+1), (eulerian n k : ℚ) * (P n k).eval x
    · rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have h : (P (n+1) (k+1)).eval x = (x-k-1) * (P n k).eval x := by
        simp [P, ascPochhammer_succ_left, eval_comp]; ring_nf
      rw [h]
      simp [P, ascPochhammer_succ_eval, eval_comp]
      ring
    · rw [ih, Nat.factorial_succ]; push_cast; ring

private lemma polynomials (n : ℕ) :
    ∑ k ∈ range (n+1), C (eulerian n k : ℚ) * P (n+1) k =
      C (n.factorial : ℚ) * ((Polynomial.bernoulli (n+1)).comp (1+X) - C (bernoulli' (n+1))) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨m, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_mul, eval_sub, eval_C, eval_comp, eval_add,
    eval_one, eval_X]
  induction m with
  | zero =>
    rw [Nat.cast_zero, add_zero, bernoulli_eval_one, sub_self, mul_zero]
    exact sum_eq_zero fun k hk => by
      simp [P, eval_comp, ascPochhammer_eval_neg_coe_nat_of_lt (mem_range.1 hk)]
  | succ m ih =>
    have e (k : ℕ) : (P (n+1) k).eval (m+1 : ℚ) =
        (P (n+1) k).eval (m:ℚ) + (n+1) * (P n k).eval (m+1 : ℚ) := by
      simpa [P, eval_comp, sub_add_eq_add_sub] using
        congrArg (eval ((m:ℚ)-k)) (ascPochhammer_succ_comp_X_add_one (S := ℚ) n)
    rw [add_comm 1] at ih
    rw [Nat.cast_succ, bernoulli_eval_one_add, Nat.add_sub_cancel]
    simp only [e, mul_add, sum_add_distrib, mul_left_comm _ ((n:ℚ)+1), ← mul_sum]
    rw [worpitzky, ih]
    push_cast
    ring

private lemma weight (n k : ℕ) (hk : k ≤ n) :
    k.factorial * (n-k).factorial * L n = (n+1).factorial * bracket n k := by
  have h : n.choose k * bracket n k = (range (n+1)).lcm n.choose :=
    Nat.mul_div_cancel' (dvd_lcm (mem_range_succ_iff.2 hk))
  rw [period, ← h, Nat.factorial_succ, ← Nat.choose_mul_factorial_mul_factorial hk]
  ring

private lemma identityRow (n : ℕ) :
    bernoulli' n = ((∑ k ∈ range (n+1), (-1 : ℤ)^k * (T n k : ℤ) : ℤ) : ℚ) /
      (L n : ℚ) := by
  have hL : (L n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (lcm_ne_zero_iff.2 fun j _ => j.succ_ne_zero)
  have hf : ((n+1).factorial : ℚ) ≠ 0 := by positivity
  have h := congrArg (fun p => (derivative p).eval 0) (polynomials n)
  simp [derivative_comp, derivative_bernoulli_add_one, eval_finsetSum, eval_comp] at h
  have e : ((n+1).factorial : ℚ) * bernoulli' n = n.factorial * ((n+1) * bernoulli' n) := by
    push_cast [Nat.factorial_succ]; ring
  rw [eq_div_iff hL]
  apply mul_left_cancel₀ hf
  rw [← mul_assoc, e, ← h, sum_mul, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn := mem_range_succ_iff.1 hk
  have hw : (k.factorial : ℚ) * (n-k).factorial * L n =
      ((n+1).factorial : ℚ) * bracket n k := by exact_mod_cast weight n k hkn
  rw [linearTerm n k hkn, T]
  push_cast
  linear_combination ((eulerian n k : ℚ) * (-1 : ℚ)^k) * hw

end RowProof

theorem OMA.solution : type_of% @OMA.S_mo_447278_c2.main := by
  refine ⟨RowProof.identityRow, fun n k _ => ?_⟩
  rw [Nat.card_prod, Nat.card_fin, (RowProof.histories n k).2]
  rfl
