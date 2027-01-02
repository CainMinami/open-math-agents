import OMAStatements.S_oeis_a386368_c2

/-!
# A386368: proof of Mathar's recurrence for n >= 4

With T(M,m) = Sum_{k<=m} 5^(m-k) C(M,k), two Pascal steps show that
Sum_{i+j=m} C(6i,i) C(s+6j,j) = T(s+6m+1,m) for all s, m; so a(m+1) = T(6m+5,m).
Since 5 T(M+1,m+1) = 6 T(M,m+1) - C(M,m+1), six steps give a first-order recurrence for a(m+1)
with a hypergeometric inhomogeneous term, and Mathar's recurrence is a consequence of it.
-/

namespace OMA.P_oeis_a386368_c2

open Finset OMA.S_oeis_a386368_c2

def T (M m : ℕ) : ℕ := ∑ k ∈ range (m + 1), 5 ^ (m - k) * M.choose k

def G (s m : ℕ) : ℕ :=
  ∑ p ∈ antidiagonal m, (6 * p.1).choose p.1 * (s + 6 * p.2).choose p.2

lemma T_zero (M : ℕ) : T M 0 = 1 := by simp [T]

lemma T_succ (M m : ℕ) : T M (m + 1) = 5 * T M m + M.choose (m + 1) := by
  unfold T
  rw [sum_range_succ, mul_sum]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := by simpa [Nat.lt_succ_iff] using hk
    rw [Nat.succ_sub hk', pow_succ]; ring
  · simp

lemma T_pascal (M m : ℕ) : T (M + 1) (m + 1) = T M (m + 1) + T M m := by
  induction m with
  | zero => simp [T, sum_range_succ]; ring
  | succ m ih =>
    rw [T_succ (M + 1) (m + 1), ih, T_succ M (m + 1), Nat.choose_succ_succ' M (m + 1)]
    have := T_succ M m
    omega

lemma G_zero (s : ℕ) : G s 0 = 1 := by simp [G]

lemma G_pascal (s m : ℕ) : G (s + 1) (m + 1) = G s (m + 1) + G (s + 6) m := by
  unfold G
  rw [Nat.sum_antidiagonal_succ', Nat.sum_antidiagonal_succ']
  simp only [Nat.choose_zero_right]
  rw [add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [show s + 1 + 6 * (p.2 + 1) = (s + 6 + 6 * p.2) + 1 by ring,
    show s + 6 * (p.2 + 1) = s + 6 + 6 * p.2 by ring, Nat.choose_succ_succ']
  ring

lemma central (j : ℕ) : (6 * (j + 1)).choose (j + 1) = 6 * (5 + 6 * j).choose j := by
  have h := Nat.add_one_mul_choose_eq (5 + 6 * j) j
  rw [show 5 + 6 * j + 1 = 6 * (j + 1) by ring] at h
  have : (j + 1) * (6 * (j + 1)).choose (j + 1) = (j + 1) * (6 * (5 + 6 * j).choose j) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) this

lemma G_base (m : ℕ) : G 0 (m + 1) = 6 * G 5 m + (6 * (m + 1)).choose (m + 1) := by
  unfold G
  rw [Nat.sum_antidiagonal_succ', mul_sum, add_comm]
  congr 1
  · refine sum_congr rfl fun p _ => ?_
    have := central p.2
    simp only [zero_add] at *
    rw [this]; ring
  · simp

lemma G_eq_T (m : ℕ) : ∀ s, G s m = T (s + 6 * m + 1) m := by
  induction m with
  | zero => intro s; rw [G_zero, T_zero]
  | succ m ih =>
    intro s
    induction s with
    | zero =>
      rw [G_base, ih 5, T_pascal, T_succ]
      rw [show 0 + 6 * (m + 1) = 5 + 6 * m + 1 by ring, show 6 * (m + 1) = 5 + 6 * m + 1 by ring]
      ring
    | succ s ihs =>
      rw [G_pascal, ihs, ih (s + 6), show s + 1 + 6 * (m + 1) + 1 = (s + 6 * (m + 1) + 1) + 1 by ring,
        T_pascal (s + 6 * (m + 1) + 1) m, show s + 6 + 6 * m + 1 = s + 6 * (m + 1) + 1 by ring]

lemma a_eq (m : ℕ) : a (m + 1) = T (6 * m + 5) m := by
  have h := G_eq_T m 4
  rw [show 4 + 6 * m + 1 = 6 * m + 5 by ring] at h
  rw [← h]
  unfold a G
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := by simpa [Nat.lt_succ_iff] using hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk'
  congr 2 <;> simp <;> omega

lemma T_step (M m : ℕ) :
    (T (M + 1) (m + 1) : ℚ) = (6 * T M (m + 1) - M.choose (m + 1)) / 5 := by
  have h1 : (T (M + 1) (m + 1) : ℚ) = T M (m + 1) + T M m := by exact_mod_cast T_pascal M m
  have h2 : (T M (m + 1) : ℚ) = 5 * T M m + M.choose (m + 1) := by exact_mod_cast T_succ M m
  linarith

lemma choose_step (j i : ℕ) : ((6 * j + 5 + (i + 1)).choose (j + 1) : ℚ) =
    (6 * j + 5 + i).choose (j + 1) * (6 * (j : ℚ) + 6 + i) / (5 * (j : ℚ) + 5 + i) := by
  have h := Nat.choose_mul_succ_eq (6 * j + 5 + i) (j + 1)
  rw [show 6 * j + 5 + i + 1 - (j + 1) = 5 * j + 5 + i by omega] at h
  have h' : ((6 * j + 5 + i).choose (j + 1) : ℚ) * (6 * j + 5 + i + 1) =
      (6 * j + 5 + i + 1).choose (j + 1) * (5 * j + 5 + i) := by exact_mod_cast h
  have hp : (5 * (j : ℚ) + 5 + i) ≠ 0 := by positivity
  rw [eq_div_iff hp, show 6 * j + 5 + (i + 1) = 6 * j + 5 + i + 1 by ring, ← h']
  ring

def c (j : ℕ) : ℚ := (6 * j + 5).choose (j + 1)

def D (x : ℚ) : ℚ := (5 * x + 5) * (5 * x + 6) * (5 * x + 7) * (5 * x + 8) * (5 * x + 9)

def N (x : ℚ) : ℚ := (50561280) * x ^ 0 + (155209680) * x ^ 1 + (176252400) * x ^ 2 + (87804000) * x ^ 3 + (16200000) * x ^ 4 + (0) * x ^ 5

lemma a_step (j : ℕ) :
    (a (j + 2) : ℚ) = (5 * 6 ^ 6 * a (j + 1) + N j / D j * c j) / 5 ^ 6 := by
  have e0 : (T (6 * j + 5) (j + 1) : ℚ) = 5 * a (j + 1) + c j := by
    rw [a_eq]; unfold c; exact_mod_cast T_succ (6 * j + 5) j
  have ht : (a (j + 2) : ℚ) = T (6 * j + 11) (j + 1) := by
    rw [a_eq (j + 1), show 6 * (j + 1) + 5 = 6 * j + 11 by ring]
  have t0 := T_step (6 * j + 5) j
  have t1 := T_step (6 * j + 6) j
  have t2 := T_step (6 * j + 7) j
  have t3 := T_step (6 * j + 8) j
  have t4 := T_step (6 * j + 9) j
  have t5 := T_step (6 * j + 10) j
  have c0 := choose_step j 0
  have c1 := choose_step j 1
  have c2 := choose_step j 2
  have c3 := choose_step j 3
  have c4 := choose_step j 4
  norm_num [add_assoc] at t0 t1 t2 t3 t4 t5 c0 c1 c2 c3 c4 e0 ht
  have hc : (((6 * j + 5).choose (j + 1) : ℕ) : ℚ) = c j := rfl
  rw [hc] at c0 t0
  rw [ht, t5, t4, t3, t2, t1, t0, e0, c4, c3, c2, c1, c0]
  unfold N D
  have hj : (0 : ℚ) ≤ j := by positivity
  generalize (j : ℚ) = x at *
  have h0 : 5 * x + 5 ≠ 0 := by positivity
  have h1 : 5 * x + 6 ≠ 0 := by positivity
  have h2 : 5 * x + 7 ≠ 0 := by positivity
  have h3 : 5 * x + 8 ≠ 0 := by positivity
  have h4 : 5 * x + 9 ≠ 0 := by positivity
  field_simp
  ring

lemma c_step (j : ℕ) : c (j + 1) = c j *
    ((6 * (j : ℚ) + 6) * (6 * j + 7) * (6 * j + 8) * (6 * j + 9) * (6 * j + 10) * (6 * j + 11)) /
      (D j * (j + 2)) := by
  have c0 := choose_step j 0
  have c1 := choose_step j 1
  have c2 := choose_step j 2
  have c3 := choose_step j 3
  have c4 := choose_step j 4
  have h := Nat.add_one_mul_choose_eq (6 * j + 10) (j + 1)
  have h' : (6 * (j : ℚ) + 11) * (6 * j + 10).choose (j + 1) =
      c (j + 1) * (j + 2) := by
    unfold c
    rw [show 6 * (j + 1) + 5 = 6 * j + 10 + 1 by ring]
    have h2 : (((6 * j + 10 + 1) * (6 * j + 10).choose (j + 1) : ℕ) : ℚ) =
      ((6 * j + 10 + 1).choose (j + 1 + 1) * (j + 1 + 1) : ℕ) := by exact_mod_cast h
    push_cast at h2
    linear_combination h2
  norm_num [add_assoc] at c0 c1 c2 c3 c4
  have hc : (((6 * j + 5).choose (j + 1) : ℕ) : ℚ) = c j := rfl
  rw [hc] at c0
  rw [c4, c3, c2, c1, c0] at h'
  have hj : (0 : ℚ) ≤ j := by positivity
  have hx : (j : ℚ) + 2 ≠ 0 := by positivity
  rw [← mul_div_cancel_right₀ (c (j + 1)) hx, ← h']
  unfold D
  generalize (j : ℚ) = x at *
  have h0 : 5 * x + 5 ≠ 0 := by positivity
  have h1 : 5 * x + 6 ≠ 0 := by positivity
  have h2 : 5 * x + 7 ≠ 0 := by positivity
  have h3 : 5 * x + 8 ≠ 0 := by positivity
  have h4 : 5 * x + 9 ≠ 0 := by positivity
  field_simp

def Q (x : ℚ) : ℚ :=
  (6 * x + 6) * (6 * x + 7) * (6 * x + 8) * (6 * x + 9) * (6 * x + 10) * (6 * x + 11)

set_option maxHeartbeats 2000000 in
-- one polynomial identity of degree 23 in `x`
lemma final (x A K a2 a3 a4 : ℚ)
    (h2 : a2 = (5 * 6 ^ 6 * A + N x * D (x + 1) * D (x + 2) * (x + 2) * (x + 3) * K) / 5 ^ 6)
    (h3 : a3 = (5 * 6 ^ 6 * a2 + N (x + 1) * D (x + 2) * (x + 3) * Q x * K) / 5 ^ 6)
    (h4 : a4 = (5 * 6 ^ 6 * a3 + N (x + 2) * Q x * Q (x + 1) * K) / 5 ^ 6) :
    48828125 * ( (x + 4) - 1) * (5 * (x + 4) - 4) * (5 * (x + 4) - 3) * (432862082629612805 * (x + 4) -
      769306661967834399) * (5 * (x + 4) - 2) * (5 * (x + 4) - 1) * a4 + 1125000 *
      (-405245406115816219575000 * (x + 4) ^ 6 + 2613180799468910510392500 * (x + 4) ^ 5 -
      7667164406968651479521250 * (x + 4) ^ 4 + 13834502135358262506660375 * (x + 4) ^ 3 -
      16251583347734702117341345 * (x + 4) ^ 2 + 11251247074043948959380314 * (x + 4) -
      3395699069351241765495720) * a3 + 33592320 * (142281690918326440537500 * (x + 4)
      ^ 6 - 1266424338521609272012500 * (x + 4) ^ 5 + 5236041263583271687953750 * (x + 4) ^ 4 -
      12786608152035075786775875 * (x + 4) ^ 3 + 18838556229131595646260055 * (x + 4) ^ 2 -
      15323925851720394901667853 * (x + 4) + 5240681406952416812161236) * a2 -
      53444359913472 * (6 * (x + 4) - 17) * (395547729523405 * (x + 4) - 538181211711288) * (6 * (x + 4) - 13) * (3 * (x + 4) - 7) * (2 * (x + 4) - 5) * (3 * (x + 4) - 8) * A = 0 := by
  rw [h4, h3, h2]
  unfold N D Q
  ring

lemma D_ne (x : ℚ) (hx : 0 ≤ x) : D x ≠ 0 := by unfold D; positivity

end OMA.P_oeis_a386368_c2

open OMA.S_oeis_a386368_c2 OMA.P_oeis_a386368_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386368_c2.main := by
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show j + 4 - 1 = j + 3 by omega, show j + 4 - 2 = j + 2 by omega,
    show j + 4 - 3 = j + 1 by omega]
  have hj : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  have d0 := D_ne j hj
  have d1 := D_ne (j + 1) (by positivity)
  have d2 := D_ne (j + 2) (by positivity)
  have x2 : (j : ℚ) + 2 ≠ 0 := by positivity
  have x3 : (j : ℚ) + 3 ≠ 0 := by positivity
  have s1 := a_step j
  have s2 := a_step (j + 1)
  have s3 := a_step (j + 2)
  have k1 := c_step j
  have k2 := c_step (j + 1)
  rw [show j + 1 + 2 = j + 3 by ring, show j + 1 + 1 = j + 2 by ring] at s2
  rw [show j + 2 + 2 = j + 4 by ring, show j + 2 + 1 = j + 3 by ring] at s3
  rw [show j + 1 + 1 = j + 2 by ring] at k2
  rw [← @Int.cast_inj ℚ]
  push_cast at s1 s2 s3 k1 k2 ⊢
  have k1' : c (j + 1) = c j * Q j / (D j * (j + 2)) := k1
  have k2' : c (j + 2) = c (j + 1) * Q (j + 1) / (D (j + 1) * (j + 3)) := by
    rw [k2]; unfold Q; congr 2; ring
  refine final j (a (j + 1)) (c j / (D j * D (j + 1) * D (j + 2) * (j + 2) * (j + 3)))
    (a (j + 2)) (a (j + 3)) (a (j + 4)) ?_ ?_ ?_
  · rw [s1]; congr 2; field_simp
  · rw [s2, k1']; congr 2; field_simp
  · rw [s3, k2', k1']; congr 2; field_simp
