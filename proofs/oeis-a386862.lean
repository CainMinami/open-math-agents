import OMAStatements.S_oeis_a386862

/-!
An alternative to the factorial telescoping proof by @vivanpoddar.
We prove R. J. Mathar's three-term relation from https://oeis.org/A386862
by formal differentiation, then combine its shifts to get the stated relation.
-/

open Finset PowerSeries OMA.S_oeis_a386862
open Derivation (leibniz leibniz_pow)

abbrev S := ℤ⟦X⟧
noncomputable abbrev D := derivative ℤ


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a333093.lean#L424-L429 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/mo-59653.R1.lean#L34-L43 (via LTS Wiki)
lemma diagonal (n d : ℕ) (c : ℤ) (Z : S) (hz : (1 - C c * X) * Z = 1) :
    coeff n ((1 + X : S)^(2*n+d) * Z^n) =
      ∑ k ∈ range (n+1), c^(n-k) * ((2*n+d).choose k : ℤ) *
        ((2*n-k-1).choose (n-k) : ℤ) := by
  rw [show (1 + X : S)^(2*n+d) =
    (((1 + Polynomial.X)^(2*n+d) : Polynomial ℤ) : S) by simp,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk => ?_
  rw [Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
  cases n with
  | zero => simp
  | succ n =>
    have h := congrArg (rescale c) (mk_add_choose_mul_one_sub_pow_eq_one ℤ n)
    rw [map_mul, map_pow, map_sub, map_one, rescale_X] at h
    have hp := congrArg (· ^ (n+1)) hz
    rw [mul_pow, one_pow] at hp
    have := mem_range.mp hk
    rw [← left_inv_eq_right_inv h hp, coeff_rescale, coeff_mk,
      Nat.choose_symm_add (a := n), show n+(n+1-k) = 2*(n+1)-k-1 by omega]
    ac_rfl


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a162548.lean#L100-L107 (via LTS Wiki)
/-- Euler coefficient cancellation, applied to A^(a+1) Z^b R with B Z = 1. -/
lemma euler (a b : ℕ) (A B Z c R : S)
    (ha : D A = 1) (hb : D B = -c) (hz : B * Z = 1) :
    coeff (b+1) (A^a * Z^(b+1) *
      (X * (((a+1 : S) * B + c * (b : S) * A) * R + A * B * D R)
       - (b+1 : S) * A * B * R)) = 0 := by
  have dz : D Z = c * Z^2 := by
    have h := congrArg (D) hz
    rw [leibniz, smul_eq_mul, smul_eq_mul, hb, derivative_one] at h
    linear_combination Z * h - D Z * hz
  have dp (k : ℕ) : D (Z^k) = k * c * Z^(k+1) := by
    rcases k with _|k
    · simp
    · rw [leibniz_pow, dz, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      ring
  let f := A^(a+1) * Z^b * R
  have h : coeff (b+1) (X * D f - C (b+1 : ℤ) * f) = 0 := by
    rw [map_sub, coeff_succ_X_mul, coeff_derivative, coeff_C_mul]
    ring
  rw [← h]
  congr 1
  dsimp only [f]
  rw [leibniz, leibniz, dp, leibniz_pow, ha,
    Nat.add_sub_cancel, map_add, map_one, map_natCast]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  linear_combination A^a * Z^b *
    (X * (((a : S)+1) * R + A * D R) - ((b : S)+1) * A * R) * hz

/-- Shift every lag to one coefficient of the same series. -/
lemma shift (d r n j : ℕ) (A B Z : S) (hz : B * Z = 1)
    (hj : j ≤ r) (hr : r ≤ n) :
    coeff n (A^(2*(n-r)+d) * Z^n * (X^j * A^(2*(r-j)) * B^j)) =
      coeff (n-j) (A^(2*(n-j)+d) * Z^(n-j)) := by
  have h : Z^n * B^j = Z^(n-j) := by
    nth_rw 1 [← Nat.sub_add_cancel (hj.trans hr)]
    rw [pow_add, mul_assoc, ← mul_pow, mul_comm Z, hz, one_pow, mul_one]
  rw [mul_assoc (X^j), mul_left_comm _ (X^j), mul_mul_mul_comm (A^_), ← pow_add, h, show 2*(n-r)+d+2*(r-j)=2*(n-j)+d by omega, coeff_X_pow_mul', if_pos (hj.trans hr)]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a177111.lean#L183-L185 (via LTS Wiki)
set_option maxHeartbeats 1200000 in
/-- Mathar's shorter recurrence holds starting at n = 2. -/
lemma three (n : ℕ) (hn : 2 ≤ n) :
    let x : ℤ := n
    (2*x*(5*x-7)) * a n
      + (-115*x^2+226*x-64) * a (n-1)
      + (-6*(5*x-2)*(2*x-1)) * a (n-2) = 0 := by
  dsimp only
  let A : S := 1 + X
  let B : S := 1 - C (2 : ℤ) * X
  let Z := rescale (2 : ℤ) (mk 1)
  have hz : B * Z = 1 := by
    rw [mul_comm]
    simpa only [map_mul, map_sub, map_one, rescale_X] using congrArg (rescale (2 : ℤ)) (mk_one_mul_one_sub_eq_one ℤ)
  let P := A^(2*(n-2)+1) * Z^n
  let T (j : ℕ) := (X : S)^j * A^(2*(2-j)) * B^j
  have term (j : ℕ) (hj : j ≤ 2) (q : ℤ) :
      coeff n (P * (C q * T j)) = q * a (n-j) := by
    rw [mul_left_comm, coeff_C_mul, shift 1 2 n j A B Z hz hj hn]
    have h := diagonal (n-j) 1 2 Z hz
    simpa [A, a] using congrArg (q * ·) h
  let y : ℤ := n
  let R : S := C (-2*(y-1)*(5*y-7))
    + C (25*y^2-60*y+8) * X
    + C (5*(y-1)*(25*y-8)) * X^2
  have he := euler (2*(n-2)+1) (n-1) A B Z (C 2) R (by simp [A]) (by simp only [B, map_sub, derivative_one, leibniz, derivative_C, derivative_X]; simp) hz
  have h1 : 1 ≤ n := by omega
  rw [Nat.sub_add_cancel h1] at he
  apply mul_left_cancel₀ (show (n : ℤ)-1 ≠ 0 by omega)
  rw [mul_zero, mul_add, mul_add]
  simp only [← mul_assoc]
  erw [← term 0 (by decide), ← term 1 (by decide), ← term 2 (by decide),
    ← map_add, ← map_add, ← mul_add, ← mul_add]
  refine Eq.trans ?_ he
  congr 2
  simp only [R, Derivation.map_add, leibniz, leibniz_pow,
    derivative_C, derivative_X, smul_eq_mul, nsmul_eq_mul]
  norm_num [A, B, T, y, Nat.cast_sub hn, Nat.cast_sub h1]
  ring



set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386862.main := by
  intro n hn
  have h₀ := three n (by omega)
  have h₁ := three (n-1) (by omega)
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.sub_sub] at h₁
  apply mul_left_cancel₀ (show 5*(n : ℤ)-7 ≠ 0 by omega)
  rw [mul_zero]
  linear_combination 4 * h₀ + 27 * h₁
