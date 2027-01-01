import OMAStatements.S_oeis_a186740_c2

/-! Columns: the squares `y j = (2 cos (jπ/(2q+1)))^2` are the roots of the reversed denominator
(a Chebyshev polynomial of the second kind), so the denominator is `∏ (1 - y j X)`.
Rows: a sum over roots of unity gives `T n q = ((2q+1) C(2n,n) - 4^n)/2` for `n ≤ q`. -/

namespace OMA.P_oeis_a186740_c2

open OMA.S_oeis_a186740_c2

/-! ### The Chebyshev polynomial -/

noncomputable def G (m : ℕ) (z : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (m + 1), (-1) ^ s * ((m - s).choose s : ℝ) * z ^ (m - 2 * s)

lemma G_rec (m : ℕ) (z : ℝ) : G (m + 2) z = z * G (m + 1) z - G m z := by
  have h1 : G (m + 2) z = z ^ (m + 2) + ∑ s ∈ Finset.range (m + 1),
      (-1) ^ (s + 1) * ((m + 1 - s).choose (s + 1) : ℝ) * z ^ (m - 2 * s) := by
    unfold G
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have : (m + 2 - (m + 1 + 1)).choose (m + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_zero, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show m + 2 - (s + 1) = m + 1 - s by omega, show m + 2 - 2 * (s + 1) = m - 2 * s by omega]
  have h2 : G (m + 1) z = z ^ (m + 1) + ∑ s ∈ Finset.range (m + 1),
      (-1) ^ (s + 1) * ((m - s).choose (s + 1) : ℝ) * z ^ (m + 1 - 2 * (s + 1)) := by
    unfold G
    rw [Finset.sum_range_succ', add_comm]
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_zero]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show m + 1 - (s + 1) = m - s by omega]
  rw [h1, h2]
  unfold G
  rw [mul_add, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_range.mp hs
  rw [show m + 1 - s = (m - s) + 1 by omega, Nat.choose_succ_succ']
  rcases Nat.lt_or_ge (m - s) (s + 1) with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; push_cast; ring
  · rw [show m - 2 * s = (m + 1 - 2 * (s + 1)) + 1 by omega]; push_cast; ring

lemma G_sin (t : ℝ) (m : ℕ) : G m (2 * Real.cos t) * Real.sin t = Real.sin ((m + 1) * t) ∧
    G (m + 1) (2 * Real.cos t) * Real.sin t = Real.sin ((m + 2) * t) := by
  induction m with
  | zero =>
    constructor
    · simp [G]
    · have : Real.sin (((0 : ℕ) + 2 : ℝ) * t) = 2 * Real.sin t * Real.cos t := by
        rw [← Real.sin_two_mul]; norm_num
      rw [this]; simp [G, Finset.sum_range_succ]; ring
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by rw [h2]; push_cast; congr 1; ring, ?_⟩
    rw [G_rec, sub_mul, mul_assoc, h2, h1]
    have e1 : ((m + 1 : ℕ) + 2 : ℝ) * t = ((m : ℝ) + 2) * t + t := by push_cast; ring
    have e2 : ((m : ℝ) + 1) * t = ((m : ℝ) + 2) * t - t := by ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]; ring

/-! ### The columns -/

noncomputable def th (q j : ℕ) : ℝ := (j : ℝ) * Real.pi / (2 * (q : ℝ) + 1)
noncomputable def y (q j : ℕ) : ℝ := (2 * Real.cos (th q j)) ^ 2

lemma T_eq (n q : ℕ) : T n q = ∑ j ∈ Finset.Icc 1 q, y q j ^ n := by
  unfold T y th
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_pow]

lemma th_mem {q j : ℕ} (h : j ∈ Finset.Icc 1 q) : 0 < th q j ∧ th q j < Real.pi / 2 := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp h
  have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have h2' : (j : ℝ) ≤ q := by exact_mod_cast h2
  have hp := Real.pi_pos
  unfold th
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith

lemma y_inj (q : ℕ) : Set.InjOn (y q) (Finset.Icc 1 q : Finset ℕ) := by
  intro i hi j hj h
  have hi' := th_mem (Finset.mem_coe.mp hi)
  have hj' := th_mem (Finset.mem_coe.mp hj)
  have ci := Real.cos_pos_of_mem_Ioo ⟨by linarith [hi'.1, Real.pi_pos], hi'.2⟩
  have cj := Real.cos_pos_of_mem_Ioo ⟨by linarith [hj'.1, Real.pi_pos], hj'.2⟩
  have h1 : 2 * Real.cos (th q i) = 2 * Real.cos (th q j) :=
    (pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).mp h
  have h2 := Real.injOn_cos ⟨hi'.1.le, by linarith [hi'.2, Real.pi_pos]⟩
    ⟨hj'.1.le, by linarith [hj'.2, Real.pi_pos]⟩ (by linarith : Real.cos (th q i) = Real.cos (th q j))
  unfold th at h2
  have hp := Real.pi_pos
  rw [div_left_inj' (by positivity)] at h2
  exact_mod_cast mul_right_cancel₀ hp.ne' h2

noncomputable def c (q s : ℕ) : ℝ := (-1) ^ s * ((2 * q - s).choose s : ℝ)

open Polynomial in
/-- The reversed denominator. -/
noncomputable def P (q : ℕ) : ℝ[X] := ∑ s ∈ Finset.range (q + 1), C (c q s) * X ^ (q - s)

open Polynomial in
/-- The denominator as a polynomial. -/
noncomputable def Q (q : ℕ) : ℝ[X] := ∑ s ∈ Finset.range (q + 1), C (c q s) * X ^ s

lemma G_even (q : ℕ) (z : ℝ) : G (2 * q) z = (P q).eval (z ^ 2) := by
  unfold G P c
  rw [Polynomial.eval_finsetSum, show 2 * q + 1 = (q + 1) + q by ring, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range q), add_zero]
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← pow_mul, Nat.mul_sub]
  · intro s _
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma P_root {q j : ℕ} (h : j ∈ Finset.Icc 1 q) : (P q).eval (y q j) = 0 := by
  have hm := th_mem h
  have hs : 0 < Real.sin (th q j) := Real.sin_pos_of_pos_of_lt_pi hm.1 (by linarith [Real.pi_pos])
  have h1 := (G_sin (th q j) (2 * q)).1
  have h2 : (((2 * q : ℕ) : ℝ) + 1) * th q j = (j : ℝ) * Real.pi := by
    unfold th; push_cast; field_simp
  rw [h2, Real.sin_nat_mul_pi] at h1
  rw [y, ← G_even]
  exact (mul_eq_zero.mp h1).resolve_right hs.ne'

open Polynomial in
lemma P_prod (q : ℕ) : P q = ∏ j ∈ Finset.Icc 1 q, (X - C (y q j)) := by
  have hc : ((Finset.Icc 1 q).image (y q)).card = q := by
    rw [Finset.card_image_of_injOn (y_inj q)]; simp
  have hm : (∏ j ∈ Finset.Icc 1 q, (X - C (y q j))).Monic := monic_prod_X_sub_C _ _
  have hd : (∏ j ∈ Finset.Icc 1 q, (X - C (y q j))).degree = (q : WithBot ℕ) := by
    rw [degree_prod]; simp
  have hP : P q = X ^ q + ∑ s ∈ Finset.range q, C (c q (s + 1)) * X ^ (q - (s + 1)) := by
    unfold P
    rw [Finset.sum_range_succ', add_comm]; simp [c]
  have hlt : (∑ s ∈ Finset.range q, C (c q (s + 1)) * X ^ (q - (s + 1))).degree < (q : WithBot ℕ) := by
    rw [← mem_degreeLT]
    refine Submodule.sum_mem _ fun s hs => mem_degreeLT.mpr ?_
    refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
    have := Finset.mem_range.mp hs
    exact_mod_cast (by omega : q - (s + 1) < q)
  have hPm : (P q).Monic := by rw [hP]; exact monic_X_pow_add hlt
  have hPd : (P q).degree = (q : WithBot ℕ) := by
    rw [hP, degree_add_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    exact hlt
  refine eq_of_degree_sub_lt_of_eval_finset_eq ((Finset.Icc 1 q).image (y q)) ?_ ?_
  · rw [hc, ← hPd]
    exact degree_sub_lt (by rw [hPd, hd]) hPm.ne_zero (by rw [hPm.leadingCoeff, hm.leadingCoeff])
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [P_root hj, eval_prod, Finset.prod_eq_zero hj]; simp

open Polynomial in
lemma Q_prod (q : ℕ) : Q q = ∏ j ∈ Finset.Icc 1 q, (1 - C (y q j) * X) := by
  refine Polynomial.funext fun x => ?_
  rw [eval_prod]
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Q, eval_finsetSum, Finset.sum_range_succ', c]
  · have h := congrArg (eval x⁻¹) (P_prod q)
    rw [eval_prod] at h
    simp only [eval_sub, eval_C, eval_X] at h
    have h1 : (Q q).eval x = x ^ q * (P q).eval x⁻¹ := by
      simp only [Q, P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : s ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [inv_pow, show x ^ q = x ^ s * x ^ (q - s) by rw [← pow_add]; congr 1; omega]
      field_simp
    rw [h1, h]
    conv_lhs => rw [show x ^ q = ∏ _j ∈ Finset.Icc 1 q, x by simp]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    field_simp

open Polynomial in
/-- `q Q - X Q'` is the numerator. -/
lemma numer (q : ℕ) : ∑ r ∈ Finset.range q, C (((q : ℝ) - r) * c q r) * X ^ r =
    ∑ j ∈ Finset.Icc 1 q, ∏ i ∈ (Finset.Icc 1 q).erase j, (1 - C (y q i) * X) := by
  have h1 : ∑ r ∈ Finset.range q, C (((q : ℝ) - r) * c q r) * X ^ r =
      C (q : ℝ) * Q q - X * derivative (Q q) := by
    have : ∑ r ∈ Finset.range q, C (((q : ℝ) - r) * c q r) * X ^ r =
        ∑ r ∈ Finset.range (q + 1), C (((q : ℝ) - r) * c q r) * X ^ r := by
      rw [Finset.sum_range_succ]; simp
    rw [this, Q, derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [derivative_C_mul_X_pow]
    rcases s with _ | s
    · simp
    · simp only [C_mul, C_sub, Nat.add_sub_cancel, pow_succ]; ring
  have h2 : C (q : ℝ) * Q q = ∑ j ∈ Finset.Icc 1 q, Q q := by simp
  rw [h1, h2, Q_prod, derivative_prod_finset, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_prod_erase _ _ hj]
  simp only [derivative_sub, derivative_one, derivative_C_mul, derivative_X]
  ring

open PowerSeries in
lemma geom (t : ℝ) : mk (fun n => t ^ n) * (1 - C t * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, mul_comm (C t) X, ← mul_assoc, map_sub, coeff_mul_C]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_mul_X]; simp [coeff_one, pow_succ]

open PowerSeries in
lemma column (q : ℕ) : mk (fun n => T n q) * den q = num q := by
  have hd : den q = (Q q : PowerSeries ℝ) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, Q, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply]
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]; rfl
  have hn : num q = ((∑ r ∈ Finset.range q, Polynomial.C (((q : ℝ) - r) * c q r) * Polynomial.X ^ r :
      Polynomial ℝ) : PowerSeries ℝ) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply]
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, c, ← mul_assoc]; rfl
  have hT : mk (fun n => T n q) = ∑ j ∈ Finset.Icc 1 q, mk (fun n => y q j ^ n) := by
    ext n; simp [T_eq]
  have hf (i : ℕ) : Polynomial.coeToPowerSeries.ringHom (1 - Polynomial.C (y q i) * Polynomial.X) =
      (1 - C (y q i) * X : PowerSeries ℝ) := by
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hd, hn, numer, Q_prod, hT, ← Polynomial.coeToPowerSeries.ringHom_apply,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_prod_erase _ _ hj, map_mul, hf, ← mul_assoc, geom, one_mul]

/-! ### The rows -/

lemma full_sum (n q : ℕ) (h : n ≤ q) :
    ∑ j ∈ Finset.range (2 * q + 1), (y q j : ℂ) ^ n = (2 * q + 1) * ((2 * n).choose n : ℂ) := by
  set M := 2 * q + 1 with hM
  have hM0 : M ≠ 0 := by omega
  set w := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) with hw
  have hp : IsPrimitiveRoot w M := Complex.isPrimitiveRoot_exp M hM0
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hy (j : ℕ) : (y q j : ℂ) = (w ^ j)⁻¹ * (1 + w ^ j) ^ 2 := by
    have e : w ^ j = Complex.exp (th q j * Complex.I) ^ 2 := by
      rw [hw, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      have : (2 * (q : ℂ) + 1) ≠ 0 := by exact_mod_cast hM0
      unfold th; rw [hM]; push_cast; field_simp
    have hc : ((2 * Real.cos (th q j) : ℝ) : ℂ) =
        Complex.exp (th q j * Complex.I) + (Complex.exp (th q j * Complex.I))⁻¹ := by
      rw [← Complex.exp_neg]; push_cast; rw [Complex.two_cos]; ring_nf
    have hx : Complex.exp (th q j * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    rw [y, Complex.ofReal_pow, hc, e]
    field_simp
    ring
  have h1 (j : ℕ) : (y q j : ℂ) ^ n =
      ∑ r ∈ Finset.range (2 * n + 1), ((2 * n).choose r : ℂ) * (w ^ r * (w ^ n)⁻¹) ^ j := by
    rw [hy, mul_pow, ← pow_mul, add_comm 1, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [one_pow, mul_one, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm j r, mul_comm j n]
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single n]
  · rw [mul_inv_cancel₀ (pow_ne_zero _ hw0)]; simp [hM]; ring
  · intro r hr hne
    have hr' := Finset.mem_range.mp hr
    have hu : w ^ r * (w ^ n)⁻¹ ≠ 1 := by
      intro hh
      rw [mul_inv_eq_one₀ (pow_ne_zero _ hw0)] at hh
      exact hne (hp.pow_inj (by omega) (by omega) hh)
    have hu' : (w ^ r * (w ^ n)⁻¹) ^ M = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm r, mul_comm n, pow_mul, pow_mul,
        hp.pow_eq_one]; simp
    rw [geom_sum_eq hu, hu']; simp
  · intro hh; exact absurd (Finset.mem_range.mpr (by omega)) hh

lemma y_symm (q j : ℕ) (h : j ≤ q) : y q (2 * q - j) = y q (j + 1) := by
  have : th q (2 * q - j) = Real.pi - th q (j + 1) := by
    unfold th
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  rw [y, this, Real.cos_pi_sub, y]; ring

lemma row_val (n q : ℕ) (h : n ≤ q) :
    T n q = ((2 * q + 1) * ((2 * n).choose n : ℝ) - 4 ^ n) / 2 := by
  have h1 : ∑ j ∈ Finset.range (2 * q + 1), y q j ^ n = (2 * q + 1) * ((2 * n).choose n : ℝ) := by
    have := full_sum n q h
    exact_mod_cast this
  have h2 : ∑ j ∈ Finset.Icc 1 q, y q j ^ n = ∑ j ∈ Finset.range q, y q (j + 1) ^ n := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j => y q j ^ n) 0 q 1]
    congr 1
  have h3 : ∑ j ∈ Finset.range q, y q (q + j + 1) ^ n = ∑ j ∈ Finset.range q, y q (j + 1) ^ n := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [← y_symm q j (by omega)]
    congr 2; omega
  have h4 : y q 0 = 4 := by simp [y, th]; norm_num
  rw [Finset.sum_range_succ', h4, show 2 * q = q + q by ring, Finset.sum_range_add, h3] at h1
  rw [T_eq, h2]
  push_cast at h1
  linarith

open PowerSeries in
lemma rows (n : ℕ) : ∃ H : Polynomial ℝ,
    mk (fun k => T n (k + 1)) * (1 - X) ^ 2 = (H : PowerSeries ℝ) := by
  refine ⟨trunc (n + 2) (mk (fun k => T n (k + 1)) * (1 - X) ^ 2), ?_⟩
  ext m
  rw [Polynomial.coeff_coe, coeff_trunc]
  split_ifs with h
  · rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
    have e : (mk (fun k => T n (k + 1)) * (1 - X) ^ 2 : PowerSeries ℝ) =
        mk (fun k => T n (k + 1)) - mk (fun k => T n (k + 1)) * X ^ 1
          - mk (fun k => T n (k + 1)) * X ^ 1 + mk (fun k => T n (k + 1)) * X ^ 2 := by ring
    rw [e]
    simp only [map_sub, map_add, coeff_mul_X_pow', coeff_mk]
    rw [if_pos (by omega), if_pos (by omega), row_val _ _ (by omega), row_val _ _ (by omega),
      row_val _ _ (by omega), show n + 2 + k - 1 + 1 = n + k + 2 by omega,
      show n + 2 + k - 2 + 1 = n + k + 1 by omega]
    push_cast; ring

end OMA.P_oeis_a186740_c2

open OMA.S_oeis_a186740_c2 OMA.P_oeis_a186740_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a186740_c2.main :=
  ⟨fun q _ => column q, rows⟩
