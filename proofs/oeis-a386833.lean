import OMAStatements.S_oeis_a386833

/-!
An alternative to @vivanpoddar's factorial proof for https://oeis.org/A386833.
We prove a three-term relation by extracting the coefficient of an Euler derivative.
Combining its shifts then gives the longer conjectured recurrence of R. J. Mathar.
-/

open Finset PowerSeries OMA.S_oeis_a386833
open Derivation (leibniz leibniz_pow)

abbrev S := ℤ⟦X⟧
noncomputable abbrev D := derivative ℤ


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a333093.lean#L424-L429 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/mo-59653.R1.lean#L34-L43 (via LTS Wiki)
lemma diagonal (n u d w : ℕ) (hu : 2 ≤ u) (t c : ℤ) (Z : S)
    (hz : (1 - C c * X) * Z = 1) :
    coeff n ((1 + C t * X : S)^(u*n+d) * Z^((u-1)*n+w)) =
      ∑ k ∈ range (n+1), t^k * c^(n-k) * ((u*n+d).choose k : ℤ) *
        ((u*n+w-k-1).choose (n-k) : ℤ) := by
  rw [show (1 + C t * X : S)^(u*n+d) =
    rescale t (((1 + Polynomial.X)^(u*n+d) : Polynomial ℤ) : S) by simp,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk => ?_
  rw [coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, Nat.sub_mul, one_mul]
  have := mem_range.mp hk
  have := Nat.mul_le_mul_right n hu
  cases hm : u*n-n+w with
  | zero => simp [show n = 0 by omega]
  | succ m =>
    have h := congrArg (rescale c) (mk_add_choose_mul_one_sub_pow_eq_one ℤ m)
    rw [map_mul, map_pow, map_sub, map_one, rescale_X] at h
    have hp := congrArg (· ^ (m+1)) hz
    rw [mul_pow, one_pow] at hp
    rw [← left_inv_eq_right_inv h hp, coeff_rescale, coeff_mk,
      Nat.choose_symm_add (a := m), show m+(n-k) = u*n+w-k-1 by omega]
    ac_rfl


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a162548.lean#L100-L107 (via LTS Wiki)
/-- Euler coefficient cancellation, applied to A^(a+1) Z^b R with B Z = 1. -/
lemma euler (a b m : ℕ) (A B Z t c R : S)
    (ha : D A = t) (hb : D B = -c) (hz : B * Z = 1) :
    coeff (m+1) (A^a * Z^(b+1) *
      (X * (((a+1 : S) * t * B + c * (b : S) * A) * R + A * B * D R)
       - (m+1 : S) * A * B * R)) = 0 := by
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
  have h : coeff (m+1) (X * D f - C (m+1 : ℤ) * f) = 0 := by
    rw [map_sub, coeff_succ_X_mul, coeff_derivative, coeff_C_mul]
    ring
  rw [← h]
  congr 1
  dsimp only [f]
  rw [leibniz, leibniz, dp, leibniz_pow, ha,
    Nat.add_sub_cancel, map_add, map_one, map_natCast]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  linear_combination A^a * Z^b *
    (X * (((a : S)+1) * t * R + A * D R) - ((m : S)+1) * A * R) * hz

/-- Move a lag of j places into the multiplier of one common series. -/
lemma shift (u v d w n j : ℕ) (A B Z : S) (hz : B * Z = 1)
    (hj : j ≤ 2) (hn : 2 ≤ n) :
    coeff n (A^(u*(n-2)+d) * Z^(v*n+w) * (X^j * A^(u*(2-j)) * B^(v*j))) =
      coeff (n-j) (A^(u*(n-j)+d) * Z^(v*(n-j)+w)) := by
  have h : Z^(v*n+w) * B^(v*j) = Z^(v*(n-j)+w) := by
    nth_rw 1 [← Nat.sub_add_cancel (hj.trans hn)]
    rw [Nat.mul_add, add_right_comm, pow_add, mul_assoc, ← mul_pow, mul_comm Z, hz, one_pow, mul_one]
  have e : u*(n-2)+d+u*(2-j) = u*(n-j)+d := by
    rw [add_right_comm, ← Nat.mul_add, show n-2+(2-j)=n-j by omega]
  rw [mul_assoc (X^j), mul_left_comm _ (X^j), mul_mul_mul_comm (A^_), ← pow_add, h, e, coeff_X_pow_mul', if_pos (hj.trans hn)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a177111.lean#L183-L185 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a386833.lean#L965-L979 (via LTS Wiki)
set_option maxHeartbeats 4000000 in
/-- Mathar’s shorter recurrence, including the index n = 2. -/
lemma three (n : ℕ) (hn : 2 ≤ n) :
    let x : ℤ := n
    (x*(x-2)*(2*x-1)*(5*x-6)) * a n
      + (-145*x^4+594*x^3-806*x^2+405*x-54) * a (n-1)
      + (3*(x-1)*(3*x-4)*(3*x-2)*(5*x-1)) * a (n-2) = 0 := by
  dsimp only
  let A : S := 1 + C (1 : ℤ) * X
  let B : S := 1 - C (1 : ℤ) * X
  let Z : S := mk 1
  have hz : B * Z = 1 := by
    rw [mul_comm]
    simpa [B] using mk_one_mul_one_sub_eq_one ℤ
  let P := A^(3*(n-2)+1) * Z^(2*n+0)
  let T (j : ℕ) := (X : S)^j * A^(3*(2-j)) * B^(2*j)
  have term (j : ℕ) (hj : j ≤ 2) (q : ℤ) :
      coeff n (P * (C q * T j)) = q * a (n-j) := by
    rw [mul_left_comm, coeff_C_mul, shift 3 2 1 0 n j A B Z hz hj hn]
    have h := diagonal (n-j) 3 1 0 (by decide) 1 1 Z hz
    simpa [A, a] using congrArg (q * ·) h
  let y : ℤ := n
  let R : S := C (-(y-2)*(2*y-1)*(5*y-6))
    + C (35*y^3-102*y^2+79*y+6) * X
    + C (35*y^3-252*y^2+247*y-18) * X^2
    + C (225*y^3-490*y^2+293*y-30) * X^3
    + C (-5*(25*y^3-59*y^2+39*y-6)) * X^4
  have he := euler (3*(n-2)+1) (2*n+0-1) (n-1) A B Z (C 1) (C 1) R
    (by simp [A])
    (by simp [B]) hz
  have h1 : 1 ≤ n := by omega
  have hv : 1 ≤ 2*n+0 := by omega
  rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel hv] at he
  erw [← term 0 (by decide), ← term 1 (by decide), ← term 2 (by decide),
    ← map_add, ← map_add, ← mul_add, ← mul_add]
  refine Eq.trans ?_ he
  congr 2
  simp only [R, Derivation.map_add, leibniz, leibniz_pow,
    derivative_C, derivative_X, smul_eq_mul, nsmul_eq_mul]
  rw [Nat.cast_sub hv]
  norm_num [A, B, T, y, Nat.cast_sub hn, Nat.cast_sub h1]
  ring



-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a386833.lean#L981-L1005 (via LTS Wiki)
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386833.main := by
  intro n hn
  have h₀ := three n (by omega)
  have h₁ := three (n-1) (by omega)
  have h₂ := three (n-2) (by omega)
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega), Nat.sub_sub] at h₁ h₂
  let x : ℤ := n
  have hp : (x-3)*(x-2)*(5*x-11)*(5*x-6) ≠ 0 := by
    repeat' apply mul_ne_zero
    all_goals omega
  apply mul_left_cancel₀ hp
  rw [mul_zero]
  linear_combination ((x-3)*(5*x-11)) * h₀
    + (-3*(5*x-14)*(5*x-7)) * h₁
    + (-96*(x-2)*(5*x-6)) * h₂
