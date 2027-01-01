import OMAStatements.S_mo_447278_c2
open Finset Polynomial
open OMA.S_mo_447278_c2

namespace RowProof

private lemma histories (n k : ℕ) :
    Finite (History n k) ∧ Nat.card (History n k) = eulerian n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [History, eulerian] <;> infer_instance
  | succ n ih =>
    cases k with
    | zero => simpa [History, eulerian] using ih 0
    | succ k =>
      obtain ⟨ha, ea⟩ := ih (k+1)
      obtain ⟨hb, eb⟩ := ih k
      rw [History, eulerian, Nat.card_sum, Nat.card_prod, Nat.card_prod,
        Nat.card_fin, Nat.card_fin, ea, eb, mul_comm _ (k+2), mul_comm _ (n-k)]
      exact ⟨inferInstance, rfl⟩

private def L (n : ℕ) := (range (n+1)).lcm fun j => j+1
private def R (n : ℕ) := (range (n+1)).lcm fun j => n.choose j

private lemma divides (m n k : ℕ) (hn : n ≤ m) (hk : k ≤ n) :
    (n+1) * n.choose k ∣ L m := by
  induction k generalizing n with
  | zero =>
    rw [Nat.choose_zero_right, mul_one]
    exact dvd_lcm (f := fun i : ℕ => i+1) (mem_range.mpr (Nat.lt_succ_of_le hn))
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have a := ih n (by omega) (by omega)
      have b := ih (n+1) hn (by omega)
      rw [Nat.add_one_mul_choose_eq] at a
      apply Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos k)
      have h₁ : (k+1) * ((n+2) * (n+1).choose (k+1)) ∣ (n+2) * L m := by
        convert Nat.mul_dvd_mul_left (n+2) a using 1
        ring
      have h₂ : (k+1) * ((n+2) * (n+1).choose (k+1)) ∣ (n+1-k) * L m := by
        convert Nat.mul_dvd_mul_left (n+1-k) b using 1
        rw [mul_left_comm, mul_comm (k+1), Nat.choose_succ_right_eq]
        ring
      have h := Nat.dvd_sub h₁ h₂
      rwa [← Nat.sub_mul, show n+2-(n+1-k) = k+1 by omega] at h

private lemma period (n : ℕ) : L n = (n+1) * R n := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j hj
    have h : n.choose j ∣ R n := dvd_lcm (f := n.choose) hj
    apply dvd_trans _ (Nat.mul_dvd_mul_left (n+1) h)
    rw [Nat.add_one_mul_choose_eq]
    exact dvd_mul_left _ _
  · have h : n+1 ∣ L n := dvd_lcm (f := fun j : ℕ => j+1) (mem_range.mpr (by omega : n < n+1))
    obtain ⟨t, ht⟩ := h
    rw [ht, Nat.mul_dvd_mul_iff_left (by omega : 0 < n+1)]
    apply Finset.lcm_dvd
    intro k hk
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos n)
    rw [← ht]
    exact divides n n k le_rfl (Nat.le_of_lt_succ (mem_range.mp hk))

private noncomputable def P (n k : ℕ) : ℚ[X] :=
  ∏ i ∈ range n, (X + C ((i : ℚ) - k))

private lemma top (n k : ℕ) :
    P (n+1) k = P n k * (X + C ((n : ℚ) - k)) := by
  simp only [P, prod_range_succ]

private lemma bot (n k : ℕ) :
    P (n+1) (k+1) = P n k * (X + C (-((k : ℚ)+1))) := by
  unfold P
  rw [prod_range_succ']
  simp

private lemma vanish (n k : ℕ) (hk : k ≤ n) : eval 0 (P (n+1) k) = 0 := by
  rw [P, eval_prod]
  exact prod_eq_zero (mem_range.mpr (Nat.lt_succ_of_le hk) : k ∈ range (n+1)) (by simp)

private lemma linearTerm (n k : ℕ) (hk : k ≤ n) :
    (P (n+1) k).coeff 1 = (-1 : ℚ)^k * k.factorial * (n-k).factorial := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    simp [this, P]
  | succ n ih =>
    have step (j : ℕ) (hj : j ≤ n) (a : ℚ) :
        (P (n+1) j * (X + C a)).coeff 1 = (P (n+1) j).coeff 1 * a := by
      rw [mul_add, coeff_add, coeff_mul_C, coeff_mul_X, coeff_zero_eq_eval_zero,
        vanish n j hj, zero_add]
    cases k with
    | zero =>
      rw [top, step 0 (by omega), ih 0 (by omega)]
      simp [Nat.factorial_succ, mul_comm]
    | succ k =>
      rw [bot, step k (by omega), ih k (by omega), Nat.succ_sub_succ_eq_sub,
        Nat.factorial_succ, pow_succ]
      push_cast
      ring



private lemma outside (n k : ℕ) (h : n < k) : eulerian n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | omega | rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [eulerian, ih k (by omega), ih (k+1) (by omega)]

private lemma collectRow (n : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ range (n+2), (eulerian (n+1) k : ℚ) * f k =
      ∑ k ∈ range (n+1), (eulerian n k : ℚ) *
        (((k : ℚ)+1) * f k + (n-k : ℚ) * f (k+1)) := by
  let a (k : ℕ) := (eulerian n k : ℚ) * ((k : ℚ)+1) * f k
  let b (k : ℕ) := (eulerian n k : ℚ) * ((n : ℚ)-k) * f (k+1)
  have split (k : ℕ) (hk : k ∈ range (n+1)) :
      (eulerian (n+1) (k+1) : ℚ) * f (k+1) = a (k+1) + b k := by
    have h := Nat.le_of_lt_succ (mem_range.mp hk)
    simp only [a, b, eulerian, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h,
      Nat.cast_ofNat, Nat.cast_one]
    ring
  have ha : a (n+1) = 0 := by simp [a, outside n (n+1) (by omega)]
  have hz : (eulerian (n+1) 0 : ℚ) * f 0 = a 0 := by simp [a, eulerian]
  have hs := sum_range_succ' a (n+1)
  rw [sum_range_succ, ha, add_zero] at hs
  rw [sum_range_succ', sum_congr rfl split, hz, sum_add_distrib, add_right_comm, ← hs,
    ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by unfold a b; ring

private lemma worpitzky (n : ℕ) (x : ℚ) :
    ∑ k ∈ range (n+1), (eulerian n k : ℚ) * eval x (P n k) =
      (n.factorial : ℚ) * x^n := by
  induction n with
  | zero => simp [P, eulerian]
  | succ n ih =>
    rw [collectRow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ,
      show ((n : ℚ)+1) * n.factorial * (x^n * x) =
        n.factorial * x^n * (((n : ℚ)+1)*x) by ring, ← ih, sum_mul]
    apply sum_congr rfl
    intro k _
    rw [bot, top n k]
    simp only [eval_mul, eval_add, eval_C, eval_X]
    ring

private lemma difference (n k : ℕ) (x : ℚ) :
    eval (x+1) (P (n+1) k) - eval x (P (n+1) k) =
      ((n : ℚ)+1) * eval (x+1) (P n k) := by
  have h : eval x (P (n+1) k) = eval (x+1) (P n k) * (x-k) := by
    simp only [P, eval_prod, eval_add, eval_X, eval_C]
    rw [prod_range_succ']
    congr 1
    · apply prod_congr rfl
      intro i _
      push_cast
      ring
    · simp [sub_eq_add_neg]
  rw [h, top, eval_mul, eval_add, eval_X, eval_C]
  ring

private lemma powers (n m : ℕ) :
    ∑ k ∈ range (n+1), (eulerian n k : ℚ) * eval (m : ℚ) (P (n+1) k) =
      ((n+1).factorial : ℚ) * ∑ i ∈ Ico 1 (m+1), (i : ℚ)^n := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, show Ico 1 (0+1 : ℕ) = ∅ by simp, sum_empty, mul_zero]
    exact sum_eq_zero fun k hk => by rw [vanish n k (Nat.le_of_lt_succ (mem_range.mp hk)), mul_zero]
  | succ m ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ m+1), mul_add, ← ih, ← sub_eq_iff_eq_add',
      ← sum_sub_distrib, Nat.cast_succ]
    simp_rw [← mul_sub, difference, ← mul_assoc, mul_comm _ ((n : ℚ)+1), mul_assoc]
    rw [← mul_sum, worpitzky, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring


private noncomputable def F (n : ℕ) : ℚ[X] :=
  ∑ i ∈ range (n+1), C (bernoulli' i * (n+1).choose i / ((n : ℚ)+1)) * X^(n+1-i)

private lemma F_one (n : ℕ) : (F n).coeff 1 = bernoulli' n := by
  rw [F, finsetSum_coeff, sum_range_succ]
  have h (i : ℕ) (hi : i ∈ range n) : n+1-i ≠ 1 := by
    have := mem_range.mp hi
    omega
  rw [sum_eq_zero (fun i hi => by rw [coeff_C_mul, coeff_X_pow, if_neg (h i hi).symm, mul_zero]),
    zero_add, coeff_C_mul, Nat.choose_succ_self_right, show n+1-n = 1 by omega]
  simp only [pow_one, coeff_X_one, mul_one, Nat.cast_succ]
  field_simp

private lemma polynomials (n : ℕ) :
    ∑ k ∈ range (n+1), C (eulerian n k : ℚ) * P (n+1) k =
      C ((n+1).factorial : ℚ) * F n := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨m, rfl⟩
  change eval (m : ℚ) _ = eval (m : ℚ) _
  simp only [F, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [powers, sum_Ico_pow]
  congr 1
  apply sum_congr rfl
  intro i _
  ring


private lemma weight (n k : ℕ) (hk : k ≤ n) :
    k.factorial * (n-k).factorial * L n = (n+1).factorial * bracket n k := by
  have hd : n.choose k ∣ R n := dvd_lcm (f := n.choose) (mem_range.mpr (Nat.lt_succ_of_le hk))
  have he : n.choose k * bracket n k = R n := Nat.mul_div_cancel' hd
  rw [period, ← he, Nat.factorial_succ]
  calc
    _ = (n+1) * (n.choose k * k.factorial * (n-k).factorial) * bracket n k := by ring
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hk]

private lemma identityRow (n : ℕ) :
    bernoulli' n = ((∑ k ∈ range (n+1), (-1 : ℤ)^k * (T n k : ℤ) : ℤ) : ℚ) /
      (L n : ℚ) := by
  have hL : L n ≠ 0 := lcm_ne_zero_iff.mpr fun j _ => Nat.succ_ne_zero j
  have hf : ((n+1).factorial : ℚ) ≠ 0 := by positivity
  have h := congrArg (fun p : ℚ[X] => p.coeff 1) (polynomials n)
  rw [finsetSum_coeff, coeff_C_mul, F_one] at h
  rw [eq_div_iff (by exact_mod_cast hL : (L n : ℚ) ≠ 0)]
  apply mul_left_cancel₀ hf
  rw [← mul_assoc, ← h, sum_mul, Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  have hw : (k.factorial : ℚ) * (n-k).factorial * L n =
      ((n+1).factorial : ℚ) * bracket n k := by exact_mod_cast weight n k hkn
  rw [coeff_C_mul, linearTerm n k hkn, T]
  push_cast
  linear_combination ((eulerian n k : ℚ) * (-1 : ℚ)^k) * hw

end RowProof

theorem OMA.solution : type_of% @OMA.S_mo_447278_c2.main := by
  refine ⟨RowProof.identityRow, ?_⟩
  intro n k _
  rw [T, Nat.card_prod, Nat.card_fin, (RowProof.histories n k).2]

