import OMAStatements.S_oeis_a126568_c2

namespace OMA.P_oeis_a126568_c2

open OMA.S_oeis_a126568_c2

/-! ### Step 1: Recurrence for `b` (A026641) -/

lemma central_binom_succ (n : ℕ) :
    ((2 * n + 2).choose (n + 1) : ℤ) = 2 * ((2 * n + 1).choose n : ℤ) := by
  have h : (2 * n + 2).choose (n + 1) = (2 * n + 1).choose n + (2 * n + 1).choose (n + 1) :=
    Nat.choose_succ_succ (2 * n + 1) n
  have hsym : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
    rw [← Nat.choose_symm (show n ≤ 2 * n + 1 by omega)]
    congr 1; omega
  rw [h, hsym]; push_cast; ring

lemma b_rec (n : ℕ) : 2 * b (n + 1) + b n = 3 * ((2 * n + 1).choose n : ℤ) := by
  unfold b
  rw [Finset.sum_range_succ (fun j => (-1 : ℤ) ^ (n + 1 - j) * ((n + 1 + j).choose j : ℤ)) (n + 1)]
  rw [Nat.sub_self, pow_zero, one_mul, show n + 1 + (n + 1) = 2 * n + 2 by omega]
  have h1 :
      (∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + 1 - j) * ((n + 1 + j).choose j : ℤ)) +
      (∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * ((n + j).choose j : ℤ)) =
      ∑ j ∈ Finset.range n, (-1 : ℤ) ^ (n - j) * ((n + 1 + j).choose j : ℤ) := by
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun j =>
      (-1 : ℤ) ^ (n + 1 - j) * ((n + 1 + j).choose j : ℤ) +
      (-1 : ℤ) ^ (n - j) * ((n + j).choose j : ℤ)) n]
    have h0 : (-1 : ℤ) ^ (n + 1 - 0) * ((n + 1 + 0).choose 0 : ℤ) +
        (-1 : ℤ) ^ (n - 0) * ((n + 0).choose 0 : ℤ) = 0 := by
      simp [pow_succ]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hpow : (-1 : ℤ) ^ (n + 1 - (j + 1)) = (-1 : ℤ) ^ (n - j) := by congr 1; omega
    have hpow2 : (-1 : ℤ) ^ (n - (j + 1)) = -((-1 : ℤ) ^ (n - j)) := by
      rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]; ring
    have hpas : ((n + 1 + (j + 1)).choose (j + 1) : ℤ) =
        ((n + 1 + j).choose j : ℤ) + ((n + 1 + j).choose (j + 1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ (n + 1 + j) j
    rw [hpow, hpow2, hpas, show n + (j + 1) = n + 1 + j by omega]; ring
  have h2 :
      (∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + 1 - j) * ((n + 1 + j).choose j : ℤ)) +
      (∑ j ∈ Finset.range n, (-1 : ℤ) ^ (n - j) * ((n + 1 + j).choose j : ℤ)) =
      -(((2 * n + 1).choose n : ℤ)) := by
    rw [Finset.sum_range_succ (fun j => (-1 : ℤ) ^ (n + 1 - j) * ((n + 1 + j).choose j : ℤ)) n]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    have hzero : ∑ j ∈ Finset.range n,
        ((-1 : ℤ) ^ (n + 1 - j) * ((n + 1 + j).choose j : ℤ) +
         (-1 : ℤ) ^ (n - j) * ((n + 1 + j).choose j : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjn : j < n := Finset.mem_range.mp hj
      rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]; ring
    rw [hzero, zero_add, show n + 1 - n = 1 by omega, show n + 1 + n = 2 * n + 1 by omega]
    simp
  have hcb := central_binom_succ n
  linarith

/-! ### Step 2: Relation between `a` and `e(n) = ∑ C(n, k) C(2k, k)` -/

def e (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * ((2 * k).choose k : ℤ)

lemma binom_diff (f : ℕ → ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℤ) * f k) -
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * f k) =
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * f (k + 1) := by
  rw [Finset.sum_range_succ' (fun k => ((n + 1).choose k : ℤ) * f k) (n + 1)]
  rw [Finset.sum_range_succ' (fun k => (n.choose k : ℤ) * f k) n]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [Finset.sum_range_succ (fun k => ((n + 1).choose (k + 1) : ℤ) * f (k + 1)) n]
  rw [Finset.sum_range_succ (fun k => (n.choose k : ℤ) * f (k + 1)) n]
  have hsub :
      (∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℤ) * f (k + 1)) -
      (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℤ) * f (k + 1)) =
      ∑ k ∈ Finset.range n, (n.choose k : ℤ) * f (k + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpas : ((n + 1).choose (k + 1) : ℤ) = (n.choose k : ℤ) + (n.choose (k + 1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ n k
    rw [hpas]; ring
  simp only [Nat.choose_self, Nat.cast_one, one_mul]
  linarith

lemma a_e_rel (n : ℕ) : 4 * a (n + 1) - 2 * a n = 3 * (e (n + 1) - e n) := by
  have ha := binom_diff b n
  have he := binom_diff (fun k => ((2 * k).choose k : ℤ)) n
  change a (n + 1) - a n = _ at ha
  change e (n + 1) - e n = _ at he
  have hsum :
      2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * b (k + 1)) + a n =
      3 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * ((2 * k + 1).choose k : ℤ)) := by
    unfold a
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := b_rec k
    linear_combination (n.choose k : ℤ) * h
  have he2 :
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * ((2 * (k + 1)).choose (k + 1) : ℤ) =
      2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * ((2 * k + 1).choose k : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, central_binom_succ k]; ring
  linarith

/-! ### Step 3: WZ telescoping proof of the 2nd-order recurrence for `e` -/

def wzG (n k : ℕ) : ℤ :=
  match k with
  | 0 => 0
  | k' + 1 => -2 * ((k' + 1 : ℕ) : ℤ) * (n.choose k' : ℤ) * ((2 * k' + 1).choose k' : ℤ)

lemma wz_step (n k : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℤ) * (((n + 1).choose k : ℤ) * ((2 * k).choose k : ℤ)) -
    (6 * (n : ℤ) + 3) * ((n.choose k : ℤ) * ((2 * k).choose k : ℤ)) +
    5 * (n : ℤ) * (((n - 1).choose k : ℤ) * ((2 * k).choose k : ℤ)) =
    wzG n (k + 1) - wzG n k := by
  by_cases hkn : k ≤ n + 1
  · have h1 : ((n : ℤ) + 1) * (n.choose k : ℤ) = ((n : ℤ) + 1 - (k : ℤ)) * ((n + 1).choose k : ℤ) := by
      have hmul : (n + 1) * n.choose k = (n + 1 - k) * (n + 1).choose k := by
        by_cases h : k ≤ n
        · have hA := Nat.choose_mul_factorial_mul_factorial h
          have hB := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + 1 by omega)
          have hpos : 0 < k.factorial * (n - k).factorial :=
            Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
          apply Nat.eq_of_mul_eq_mul_right hpos
          have hfac : (n + 1 - k).factorial = (n + 1 - k) * (n - k).factorial := by
            rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
          calc (n + 1) * n.choose k * (k.factorial * (n - k).factorial)
              = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
            _ = (n + 1) * n.factorial := by rw [hA]
            _ = (n + 1).factorial := (Nat.factorial_succ n).symm
            _ = (n + 1).choose k * k.factorial * (n + 1 - k).factorial := hB.symm
            _ = (n + 1).choose k * k.factorial * ((n + 1 - k) * (n - k).factorial) := by rw [hfac]
            _ = (n + 1 - k) * (n + 1).choose k * (k.factorial * (n - k).factorial) := by ring
        · have hkeq : k = n + 1 := by omega
          subst hkeq; simp
      zify [hkn] at hmul
      exact hmul
    have h2 : (n : ℤ) * ((n - 1).choose k : ℤ) = ((n : ℤ) - (k : ℤ)) * (n.choose k : ℤ) := by
      by_cases h : k ≤ n - 1
      · have hA := Nat.choose_mul_factorial_mul_factorial h
        have hB := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
        have hpos : 0 < k.factorial * (n - 1 - k).factorial :=
          Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - 1 - k))
        have hmul : n * (n - 1).choose k = (n - k) * n.choose k := by
          apply Nat.eq_of_mul_eq_mul_right hpos
          have hfac1 : n.factorial = n * (n - 1).factorial := by
            rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]; simp
          have hfac2 : (n - k).factorial = (n - k) * (n - 1 - k).factorial := by
            rw [show n - k = (n - 1 - k) + 1 by omega, Nat.factorial_succ]
          calc n * (n - 1).choose k * (k.factorial * (n - 1 - k).factorial)
              = n * ((n - 1).choose k * k.factorial * (n - 1 - k).factorial) := by ring
            _ = n * (n - 1).factorial := by rw [hA]
            _ = n.factorial := hfac1.symm
            _ = n.choose k * k.factorial * (n - k).factorial := hB.symm
            _ = n.choose k * k.factorial * ((n - k) * (n - 1 - k).factorial) := by rw [hfac2]
            _ = (n - k) * n.choose k * (k.factorial * (n - 1 - k).factorial) := by ring
        zify [show k ≤ n by omega] at hmul
        exact hmul
      · have h0 : (n - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        by_cases hkeq : k = n
        · subst hkeq; simp [h0]
        · have h1' : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [h0, h1']
    have hcb : ∀ j : ℕ, ((2 * j + 1).choose j : ℤ) * ((j + 1 : ℕ) : ℤ) =
        ((2 * j + 1 : ℕ) : ℤ) * ((2 * j).choose j : ℤ) := by
      intro j
      have hA := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
      have hB := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j + 1 by omega)
      have hmul : (2 * j + 1).choose j * (j + 1) = (2 * j + 1) * (2 * j).choose j := by
        have hpos : 0 < j.factorial * j.factorial := Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos j)
        apply Nat.eq_of_mul_eq_mul_right hpos
        have hfac1 : (2 * j + 1).factorial = (2 * j + 1) * (2 * j).factorial := Nat.factorial_succ (2 * j)
        have hfac2 : (2 * j + 1 - j).factorial = (j + 1) * j.factorial := by
          rw [show 2 * j + 1 - j = j + 1 by omega, Nat.factorial_succ]
        calc (2 * j + 1).choose j * (j + 1) * (j.factorial * j.factorial)
            = (2 * j + 1).choose j * j.factorial * ((j + 1) * j.factorial) := by ring
          _ = (2 * j + 1).choose j * j.factorial * (2 * j + 1 - j).factorial := by rw [hfac2]
          _ = (2 * j + 1).factorial := hB
          _ = (2 * j + 1) * (2 * j).factorial := hfac1
          _ = (2 * j + 1) * ((2 * j).choose j * j.factorial * (2 * j - j).factorial) := by rw [← hA]
          _ = (2 * j + 1) * (2 * j).choose j * (j.factorial * j.factorial) := by
            rw [show 2 * j - j = j by omega]; ring
      exact_mod_cast hmul
    cases k with
    | zero =>
      simp [wzG, h2]; ring
    | succ k' =>
      have hkn' : k' ≤ n := by omega
      have h3 : (n.choose k' : ℤ) * ((n : ℤ) - (k' : ℤ)) = ((k' : ℤ) + 1) * (n.choose (k' + 1) : ℤ) := by
        have hmul : n.choose k' * (n - k') = (k' + 1) * n.choose (k' + 1) := by
          have := Nat.choose_succ_right_eq n k'
          linarith
        zify [hkn'] at hmul
        exact hmul
      have hcb1 := hcb (k' + 1)
      have hcb_step : ((2 * (k' + 1)).choose (k' + 1) : ℤ) = 2 * ((2 * k' + 1).choose k' : ℤ) := by
        rw [show 2 * (k' + 1) = 2 * k' + 2 by omega]
        exact central_binom_succ k'
      by_cases hkeq : k' = n
      · subst hkeq
        simp only [wzG, Nat.choose_self, Nat.cast_one, mul_one,
          Nat.choose_eq_zero_of_lt (show k' < k' + 1 by omega),
          Nat.choose_eq_zero_of_lt (show k' - 1 < k' + 1 by omega), Nat.cast_zero, zero_mul, mul_zero]
        rw [hcb_step]; push_cast; ring
      · have hnz : ((n : ℤ) - (k' : ℤ)) ≠ 0 := by omega
        have hnz2 : ((k' : ℤ) + 2) ≠ 0 := by omega
        apply mul_left_cancel₀ hnz
        apply mul_left_cancel₀ hnz2
        simp only [wzG]
        push_cast at h1 h2 h3 hcb1 ⊢
        linear_combination
          -((k' : ℤ) + 2) * ((n : ℤ) + 1) * ((2 * (k' + 1)).choose (k' + 1) : ℤ) * h1 +
          5 * ((k' : ℤ) + 2) * ((n : ℤ) - (k' : ℤ)) * ((2 * (k' + 1)).choose (k' + 1) : ℤ) * h2 +
          2 * ((n : ℤ) - (k' : ℤ)) * ((k' : ℤ) + 2) * (n.choose (k' + 1) : ℤ) * hcb1 -
          2 * ((k' : ℤ) + 2) * ((k' : ℤ) + 1) * ((2 * k' + 1).choose k' : ℤ) * h3 +
          ((k' : ℤ) + 2) * ((k' : ℤ) + 1) ^ 2 * (n.choose (k' + 1) : ℤ) * hcb_step
  · have h1 : (n + 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h3 : (n - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h4 : wzG n (k + 1) = 0 := by
      simp [wzG, Nat.choose_eq_zero_of_lt (show n < k by omega)]
    have h5 : wzG n k = 0 := by
      cases k with
      | zero => rfl
      | succ k' => simp [wzG, Nat.choose_eq_zero_of_lt (show n < k' by omega)]
    simp [h1, h2, h3, h4, h5]

lemma e_rec (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) + 1) * e (n + 1) - (6 * (n : ℤ) + 3) * e n + 5 * (n : ℤ) * e (n - 1) = 0 := by
  have he1 : e n = ∑ k ∈ Finset.range (n + 2), (n.choose k : ℤ) * ((2 * k).choose k : ℤ) := by
    unfold e
    rw [Finset.sum_range_succ (fun k => (n.choose k : ℤ) * ((2 * k).choose k : ℤ)) (n + 1)]
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
  have he0 : e (n - 1) = ∑ k ∈ Finset.range (n + 2), ((n - 1).choose k : ℤ) * ((2 * k).choose k : ℤ) := by
    unfold e
    rw [show n - 1 + 1 = n by omega]
    rw [Finset.sum_range_succ (fun k => ((n - 1).choose k : ℤ) * ((2 * k).choose k : ℤ)) (n + 1)]
    rw [Finset.sum_range_succ (fun k => ((n - 1).choose k : ℤ) * ((2 * k).choose k : ℤ)) n]
    simp [Nat.choose_eq_zero_of_lt (show n - 1 < n by omega),
          Nat.choose_eq_zero_of_lt (show n - 1 < n + 1 by omega)]
  rw [he1, he0]; unfold e
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hsum :
      ∑ k ∈ Finset.range (n + 2),
        (((n : ℤ) + 1) * (((n + 1).choose k : ℤ) * ((2 * k).choose k : ℤ)) -
         (6 * (n : ℤ) + 3) * ((n.choose k : ℤ) * ((2 * k).choose k : ℤ)) +
         5 * (n : ℤ) * (((n - 1).choose k : ℤ) * ((2 * k).choose k : ℤ))) =
      ∑ k ∈ Finset.range (n + 2), (wzG n (k + 1) - wzG n k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have := wz_step n k hn
    push_cast at this; exact this
  rw [hsum, Finset.sum_range_sub (wzG n) (n + 2)]
  simp [wzG, Nat.choose_eq_zero_of_lt (show n < n + 1 by omega)]

end OMA.P_oeis_a126568_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a126568_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have ha0 := OMA.P_oeis_a126568_c2.a_e_rel m
  have ha1 := OMA.P_oeis_a126568_c2.a_e_rel (m + 1)
  have ha2 := OMA.P_oeis_a126568_c2.a_e_rel (m + 2)
  have ha3 := OMA.P_oeis_a126568_c2.a_e_rel (m + 3)
  have he1 := OMA.P_oeis_a126568_c2.e_rec (m + 1) (by omega)
  have he2 := OMA.P_oeis_a126568_c2.e_rec (m + 2) (by omega)
  have he3 := OMA.P_oeis_a126568_c2.e_rec (m + 3) (by omega)
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
  simp only [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega,
    show m + 3 - 1 = m + 2 by omega] at he1 he2 he3
  push_cast at he1 he2 he3 ⊢
  have h2 : 2 * (4 * ((m : ℤ) + 4) * OMA.S_oeis_a126568_c2.a (m + 4) +
      2 * (2 * ((m : ℤ) + 4) - 7) * OMA.S_oeis_a126568_c2.a (m + 3) +
      (-163 * ((m : ℤ) + 4) + 267) * OMA.S_oeis_a126568_c2.a (m + 2) +
      10 * (23 * ((m : ℤ) + 4) - 58) * OMA.S_oeis_a126568_c2.a (m + 1) +
      75 * (-((m : ℤ) + 4) + 3) * OMA.S_oeis_a126568_c2.a m) = 0 := by
    linear_combination
      (2 * (m : ℤ) + 8) * ha3 + (3 * (m : ℤ) + 5) * ha2 + (-80 * (m : ℤ) - 190) * ha1 +
      (75 * (m : ℤ) + 75) * ha0 + 6 * he3 + 39 * he2 - 45 * he1
  omega
