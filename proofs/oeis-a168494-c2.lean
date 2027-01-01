import OMAStatements.S_oeis_a168494_c2

/-!
# Proof of the corrected recurrence for OEIS A168494

We generalize the walk count to a base offset `base`, establish the
first-return decomposition for the three periodic tail series `F_0, F_1, F_2`
in `PowerSeries ℤ`, eliminate `F_1` and `F_2` to obtain a quadratic equation
for `F_0`, and combine it with its formal derivative to get the exact
differential identity `P X F_0' + Q F_0 = 1 - 5X + 3X^2 + X^3`.
Extracting the coefficient of `X^n` for `n ≥ 4` yields the recurrence.
-/

namespace OMA.P_oeis_a168494_c2

open OMA.S_oeis_a168494_c2
open PowerSeries

private def walksGe (base : ℕ) : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | t + 1, 0 => walksGe base t 1
  | t + 1, d + 1 => walksGe base t (d + 2) + weight (base + d + 1) * walksGe base t d

private lemma walksGe_zero_eq (t d : ℕ) : walksGe 0 t d = walks t d := by
  induction t generalizing d <;> cases d <;> simp [walksGe, walks, *]

private lemma walksGe_add_three (base t d : ℕ) : walksGe (base + 3) t d = walksGe base t d := by
  have h (d) : (base + 3 + d + 1) % 3 = (base + d + 1) % 3 := by omega
  induction t generalizing d <;> cases d <;> simp [walksGe, weight, *]

private lemma walksGe_odd_eq_zero (base t d : ℕ) (h : (t + d) % 2 = 1) : walksGe base t d = 0 := by
  induction t generalizing d with
  | zero => exact if_neg (by omega)
  | succ t ih => cases d <;> simp (disch := omega) [walksGe, ih]

private lemma walksGe_first_hit (base t d : ℕ) :
    walksGe base t (d + 1) =
      ∑ s ∈ Finset.range t,
        weight (base + 1) * walksGe (base + 1) s d * walksGe base (t - 1 - s) 0 := by
  induction t generalizing d with
  | zero => simp [walksGe]
  | succ t ih =>
    cases d with
    | zero =>
      rw [walksGe, ih, Finset.sum_range_succ']
      simp [walksGe, Nat.sub_sub, add_comm 1]
    | succ d =>
      rw [walksGe, ih, ih, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_range_succ']
      simp only [walksGe, Nat.add_one_ne_zero, ↓reduceIte, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Nat.add_sub_cancel, Nat.sub_sub]
      ring_nf

private lemma sum_even (f : ℕ → ℕ) (hf : ∀ i, f (2 * i + 1) = 0) (m : ℕ) :
    ∑ s ∈ Finset.range (2 * m + 1), f s = ∑ i ∈ Finset.range (m + 1), f (2 * i) := by
  induction m <;> simp [Nat.mul_succ, Finset.sum_range_succ, *]

private def F (base : ℕ) : ℤ⟦X⟧ :=
  mk fun n => walksGe base (2 * n) 0

private lemma F_eq_cf (base : ℕ) :
    F base * (1 - weight (base + 1) • X * F (base + 1)) = 1 := by
  suffices F base = 1 + X * (weight (base + 1) • (F (base + 1) * F base)) by
    linear_combination this
  ext (_ | m)
  · simp [F, walksGe]
  have h : walksGe base (2 * (m + 1)) 0 = weight (base + 1) * ∑ i ∈ Finset.range (m + 1),
      walksGe (base + 1) (2 * i) 0 * walksGe base (2 * (m - i)) 0 := by
    rw [Nat.mul_succ, walksGe, walksGe_first_hit, sum_even, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun i _ => by
        rw [show 2 * m + 1 - 1 - 2 * i = 2 * (m - i) by omega, mul_assoc]
    · exact fun i => by simp (disch := omega) [walksGe_odd_eq_zero]
  rw [map_add, coeff_succ_X_mul, map_nsmul, coeff_mul]
  simp [F, coeff_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, h]

private lemma F0_coeff (n : ℕ) : coeff n (F 0) = a n := by
  simp [F, walksGe_zero_eq, a]

private lemma F0_quad :
    3 * (X ^ 2 - X) * F 0 ^ 2 + (1 + X) * F 0 + (X - 1) = 0 := by
  have h0 : F 0 * (1 - X * F 1) = 1 := by
    simpa [weight] using F_eq_cf 0
  have h1 : F 1 * (1 - X * F 2) = 1 := by
    simpa [weight] using F_eq_cf 1
  have h2 : F 2 * (1 - 3 * X * F 0) = 1 := by
    simpa [weight, show F 3 = F 0 by simp only [F, walksGe_add_three 0]] using F_eq_cf 2
  linear_combination (1 - 3 * X * F 0 - X) * h0 + X * F 0 * ((1 - 3 * X * F 0) * h1 + X * F 1 * h2)

private lemma F0_ode :
    (1 - 11 • X + 35 • X ^ 2 - 37 • X ^ 3 + 12 • X ^ 4) * (X * d⁄dX ℤ (F 0)) +
    (1 - 7 • X + 15 • X ^ 2 - 19 • X ^ 3 + 6 • X ^ 4) * F 0 =
    1 - 5 • X + 3 • X ^ 2 + X ^ 3 := by
  have hd := congrArg (d⁄dX ℤ) F0_quad
  have h3 : d⁄dX ℤ 3 = 0 := (d⁄dX ℤ).map_natCast 3
  simp [h3] at hd
  linear_combination (X - X ^ 2) * (1 + X - 6 * (X - X ^ 2) * F 0) * hd +
    (6 * (X - X ^ 2) * ((1 - 2 * X) * F 0 + 2 * (X - X ^ 2) * d⁄dX ℤ (F 0)) + 1 - 3 * X) * F0_quad

private lemma coeff_X_d (n : ℕ) (f : ℤ⟦X⟧) : coeff n (X * d⁄dX ℤ f) = n * coeff n f := by
  cases n <;> simp [coeff_derivative, mul_comm]

end OMA.P_oeis_a168494_c2

open OMA.P_oeis_a168494_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a168494_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (m + 4)) F0_ode
  simp [add_mul, sub_mul, smul_mul_assoc, coeff_X_pow_mul', coeff_succ_X_mul, coeff_X_d,
    coeff_derivative, coeff_one, coeff_X, coeff_X_pow, F0_coeff, -nsmul_eq_mul] at h ⊢
  linear_combination h
