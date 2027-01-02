import OMAStatements.S_oeis_a034267_c2

open OMA.S_oeis_a034267_c2 Finset

private lemma pas (x y : ℕ) : B (x+1) (y+1) = B (x+1) y + B x (y+1) := by
  unfold B
  rw [← Nat.add_assoc, Nat.choose_succ_succ', show x+1+y = x+(y+1) by omega]

private lemma conv (m j k : ℕ) :
    ∑ i ∈ range (m+1), B i j * B (m-i) k = B m (j+k+1) := by
  induction m generalizing j with
  | zero => simp [B]
  | succ m ih =>
    induction j with
    | zero =>
      rw [sum_range_succ', pas (m+0) (0+k)]
      simp only [Nat.add_sub_add_right]
      simpa [B, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        congrArg (fun z => z + B (m+1) k) (ih 0)
    | succ j hj =>
      rw [sum_range_succ', show j+1+k = j+k+1 by omega, pas m (j+k+1)]
      simp only [Nat.add_sub_add_right, pas, add_mul, sum_add_distrib]
      rw [ih]
      rw [sum_range_succ' (fun i => B i j * B (m+1-i) k) (m+1)] at hj
      simp only [Nat.add_sub_add_right, pas] at hj
      rw [← hj]
      simp [B, add_assoc, add_comm, add_left_comm]

private lemma diagonal (n : ℕ) :
    f n n = (2*n).choose (n+1) + (n+1) * (2*n).choose (n+2) := by
  match n with
  | 0 => decide
  | 1 => decide
  | m+2 =>
    unfold f
    rw [two_mul]
    congr 1
    have e : ∀ j ∈ range (m+2+1),
        ∑ i ∈ range (m+2-1), B i (j+1) * B (m+2-2-i) (m+2-j) =
          (m+2+(m+2)).choose (m+2+2) := by
      intro j hj
      have := mem_range.mp hj
      rw [show m+2-1 = m+1 by omega, show m+2-2 = m by omega, conv,
        show j+1+(m+2-j)+1 = m+2+2 by omega]
      unfold B
      rw [show m+(m+2+2) = m+2+(m+2) by omega]
    rw [sum_congr rfl e, sum_const, card_range, smul_eq_mul]

private lemma closed (n : ℕ) :
    a n = (n.centralBinom : ℚ) * n * ((n : ℚ)^2+n+1) / ((n+1 : ℚ)*(n+2)) := by
  by_cases hn : n = 0
  · subst n
    norm_num [a, diagonal]
  have p := Nat.choose_succ_right_eq (2*n) n
  have q := Nat.choose_succ_right_eq (2*n) (n+1)
  rw [show 2*n-n = n by omega] at p
  have P := congrArg (Nat.cast : ℕ → ℚ) p
  have Q := congrArg (Nat.cast : ℕ → ℚ) q
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at P Q
  rw [Nat.cast_sub (by omega : n+1 ≤ 2*n)] at Q
  push_cast at Q
  rw [a, diagonal, Nat.centralBinom_eq_two_mul_choose, eq_div_iff (by positivity)]
  push_cast
  linear_combination ((n : ℚ)^2+n+1) * P + ((n : ℚ)+1)^2 * Q

private lemma nextC (n : ℕ) :
    ((n+1).centralBinom : ℚ) = 2*(2*(n : ℚ)+1)*n.centralBinom/(n+1) := by
  rw [eq_div_iff (by positivity), mul_comm]
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a034267_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  rw [show m+2-1 = m+1 by omega, show m+2-2 = m by omega,
    closed, closed, closed, nextC (m+1), nextC m]
  push_cast
  field_simp
  ring
