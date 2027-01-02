import OMAStatements.S_oeis_a223907_c2

open PowerSeries OMA.S_oeis_a223907_c2

private theorem shiftSum (r n j : ℕ) (hr : 0 < r) :
    (∑ m ∈ Finset.range (r+1), (Nat.stirlingFirst r (m+1) : ℤ) * ((↑(m+1 : ℕ) : ℤ)+j+1)^n) =
    ∑ m ∈ Finset.range (r+1), (Nat.stirlingFirst r m : ℤ) * ((m : ℤ)+j+1)^n := by
  cases r with
  | zero => omega
  | succ r =>
    let f := fun m : ℕ => (Nat.stirlingFirst (r+1) m : ℤ) * ((m : ℤ)+j+1)^n
    have h := Finset.sum_range_succ' f (r+1+1)
    rw [Finset.sum_range_succ f] at h
    have hz : f 0 = 0 := by simp [f, Nat.stirlingFirst]
    have he : f (r+1+1) = 0 := by
      simp [f, Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self (r+1))]
    rw [hz, he, add_zero, add_zero] at h
    exact h.symm

private theorem expansion (r n j : ℕ) : moment r n j = (-1 : ℤ)^r *
    ∑ m ∈ Finset.range (r+1), (Nat.stirlingFirst r m : ℤ) * ((m : ℤ)+j+1)^n := by
  induction r generalizing j with
  | zero => simp [moment, Nat.stirlingFirst]
  | succ r ih =>
    by_cases hr : r = 0
    · subst r
      simp [moment, Finset.sum_range_succ, Nat.stirlingFirst, add_comm (1 : ℤ) (j : ℤ)]
    rw [moment, ih, ih, ← shiftSum r n j (Nat.pos_of_ne_zero hr), pow_succ (-1 : ℤ)]
    rw [Finset.sum_range_succ' (fun m : ℕ => (Nat.stirlingFirst (r+1) m : ℤ) * ((m : ℤ)+j+1)^n)]
    have hz : Nat.stirlingFirst (r+1) 0 = 0 := by simp [Nat.stirlingFirst]
    simp only [hz, Nat.cast_zero, zero_mul, add_zero, Nat.stirlingFirst_succ_succ,
      Nat.cast_add, Nat.cast_one, Nat.cast_mul, add_mul, Finset.sum_add_distrib]
    simp only [mul_assoc, ← Finset.mul_sum, add_assoc, add_comm (1 : ℤ) (j : ℤ), add_left_comm (1 : ℤ) (j : ℤ)]
    ring

private theorem four (n : ℕ) :
    a n = 6 * 2^n + 6 * 4^n + 11 * 3^n + 5^n := by
  unfold a
  unfold hatc
  rw [expansion]
  norm_num [Finset.sum_range_succ, Nat.stirlingFirst]
  <;> ring

private noncomputable def G (b k : ℤ) : PowerSeries ℤ :=
  mk fun n => if n = 0 then 0 else b * k^n

private theorem geom (b k : ℤ) :
    G b k * (C k * X - 1) = -(C (b*k) * X) := by
  rw [mul_sub, mul_one, ← mul_assoc]
  ext n
  cases n with
  | zero => simp [G, coeff_zero_eq_constantCoeff]
  | succ n =>
    have hx (p : PowerSeries ℤ) : coeff (n+1) (p * X) = coeff n p := by
      simpa using coeff_mul_X_pow p 1 n
    rw [map_sub, map_neg, hx, hx, coeff_mul_C, coeff_C]
    cases n <;> simp [G, pow_succ] <;> ring

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a223907_c2.main := by
  refine ⟨fun r n => by simpa [hatc] using expansion r n 0, ?_, ?_⟩
  · intro n _
    rw [four, pow_add, pow_add, pow_mul]
    norm_num
    <;> ring
  · have h : A = G 6 2 + G 6 4 + G 11 3 + G 1 5 := by
      ext n
      cases n <;> simp [A, G, four]
    rw [h]
    have h2 := geom 6 2
    have h3 := geom 11 3
    have h4 := geom 6 4
    have h5 := geom 1 5
    norm_num at h2 h3 h4 h5
    linear_combination
      (3*X-1)*(4*X-1)*(5*X-1)*h2 +
      (2*X-1)*(4*X-1)*(5*X-1)*h3 +
      (2*X-1)*(3*X-1)*(5*X-1)*h4 +
      (2*X-1)*(3*X-1)*(4*X-1)*h5
