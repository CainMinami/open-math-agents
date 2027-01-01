import OMAStatements.S_oeis_a116363

/-! Proof. The Catalan-triangle entry is the ballot number `C(2n-k,n) - C(2n-k,n+1)`; reflecting
`k ↦ n-k` and expanding `(1+x)^n (2+x)^n = ∑ₖ C(n,k)(1+x)^(n+k)` gives
`a(n) = [xⁿ]Qⁿ - [xⁿ⁺¹]Qⁿ` with `Q = (1+x)(2+x)`. The coefficients of `Qᵐ` satisfy the Pascal-type
rule from `Qᵐ⁺¹ = Q·Qᵐ` and the rule from `Q·(Qᵐ)' = m·Q'·Qᵐ`; a fixed combination of these gives
the recurrence (small cases `n = 2, 3` by computation). -/

namespace BallotTriangle
open OMA.S_oeis_a116363

open Polynomial Finset

noncomputable def Q : ℚ[X] := (X + 1) * (X + 1 + 1)
noncomputable def T (m j : ℕ) : ℚ := (Q^m).coeff j

lemma Qe : Q = C 2 + C 3 * X + X^2 := by
  simp only [Q, map_ofNat]; ring

lemma pas (m k : ℕ) : T (m+1) (k+2) = 2 * T m (k+2) + 3 * T m (k+1) + T m k := by
  unfold T
  rw [pow_succ', Qe]
  simp only [add_mul, coeff_add, coeff_C_mul, coeff_X_pow_mul, mul_assoc, coeff_X_mul]

lemma Rr (m j : ℕ) : 2 * ((j:ℚ)+2) * T m (j+2) + 3 * ((j:ℚ)+1) * T m (j+1) + (j:ℚ) * T m j
    = (m:ℚ) * (3 * T m (j+1) + 2 * T m j) := by
  have hd : Q * derivative (Q^m) = C (m:ℚ) * ((C 3 + C 2 * X) * Q^m) := by
    have hPd : derivative Q = C 3 + C 2 * X := by
      rw [Qe]
      simp [map_ofNat]
      ring
    rw [← hPd]
    rcases m with _ | m
    · simp
    · rw [derivative_pow, Nat.add_sub_cancel, C_eq_natCast]; push_cast; ring
  -- Extract degree j+1 directly. At degree one the quadratic term vanishes.
  have h := congrArg (fun q => q.coeff (j+1)) hd
  unfold T
  cases j <;>
    simp [Qe, add_mul, mul_assoc, coeff_X_mul, coeff_derivative, pow_two] at h ⊢ <;>
    linear_combination h

lemma Tsum (n j : ℕ) : T n j = ∑ k ∈ range (n+1), (n.choose k : ℚ) * ((n+k).choose j : ℚ) := by
  unfold T
  rw [Q, mul_pow, add_pow (X + 1 : ℚ[X]) 1 n, mul_sum, finsetSum_coeff]
  refine sum_congr rfl (fun k _ => ?_)
  rw [one_pow, mul_one, ← mul_assoc, ← pow_add, ← C_eq_natCast, coeff_mul_C, coeff_X_add_one_pow]
  ring

lemma ballot (n k : ℕ) (hk : k ≤ n) :
    catTri n (n - k) = ((n+k).choose n : ℚ) - ((n+k).choose (n+1) : ℚ) := by
  unfold catTri
  rw [show 2*n - (n-k) + 1 = (n+k) + 1 by omega, show n - (n-k) = k by omega]
  have hs : (n+k+1).choose k = (n+k+1).choose (n+1) := by
    rw [Nat.choose_symm_of_eq_add]; ring
  rw [hs, Nat.choose_succ_succ]
  have h1 := Nat.choose_succ_right_eq (n+k) n
  rw [Nat.add_sub_cancel_left] at h1
  qify at h1
  have hpos : ((n+k+1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [div_eq_iff hpos]
  push_cast [Nat.cast_sub hk] at h1 ⊢
  simp only [Nat.succ_eq_add_one] at *
  linear_combination 2 * h1

lemma conv (n : ℕ) : a n = T n n - T n (n+1) := by
  rw [Tsum, Tsum, ← sum_sub_distrib, a, ← sum_range_reflect]
  refine sum_congr rfl (fun k hk => ?_)
  simp only [mem_range] at hk
  rw [show n + 1 - 1 - k = n - k by omega, ballot n k (by omega), Nat.choose_symm (by omega)]
  ring

theorem solution_main :
    ∀ n : ℕ, 2 ≤ n →
      (2 * (n : ℚ) + 5) * ((n : ℚ) + 1) * a n
      + 4 * (-3 * (n : ℚ) ^ 2 - 9 * (n : ℚ) + 5) * a (n - 1)
      + (2 * (n : ℚ) + 7) * ((n : ℚ) - 1) * a (n - 2) = 0 := by
  intro n hn
  rw [conv, conv, conv]
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | h4
  · simp only [Tsum]; norm_num [sum_range_succ, Nat.choose]
  · simp only [Tsum]; norm_num [sum_range_succ, Nat.choose]
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  simp only [show N + 4 - 1 = N + 3 by omega, show N + 4 - 2 = N + 2 by omega]
  have r1 := Rr (N+2) N
  have r2 := Rr (N+2) (N+1)
  have r3 := Rr (N+3) N
  have r4 := Rr (N+3) (N+1)
  have r5 := Rr (N+3) (N+2)
  have r6 := Rr (N+4) (N+2)
  have r7 := Rr (N+4) (N+3)
  have p1 := pas (N+2) N
  have p2 := pas (N+2) (N+1)
  have p3 := pas (N+3) N
  have p4 := pas (N+3) (N+1)
  have hne : (2 * ((N:ℚ) + 4)) ≠ 0 := by positivity
  refine (mul_eq_zero.mp (?_ : (2 * ((N:ℚ) + 4)) * _ = 0)).resolve_left hne
  push_cast at *
  ring_nf at *
  generalize (N:ℚ) = x at *
  linear_combination
    (-7*(2*(x+2)+11)*(x+4)) * r1 + (-11*(2*(x+2)+11)*(x+4)) * r2
    + (-(x+5)*(2*(x+2)+9)) * r3 + (-(2*(x+2)+7)*(2*(x+2)+9)) * r4
    + (4*(3*(x+2)^2+21*(x+2)+25)) * r5 + ((x+5)*(2*(x+2)+9)) * r6
    + (-(2*(x+2)+9)*(x+4)) * r7
    + (7*(x+4)*(2*(x+2)+11)*(x+4)) * p1 + (-10*(x+3)*(2*(x+2)+11)*(x+4)) * p2
    + ((x+5)*(x+6)*(2*(x+2)+9)) * p3 + (-(x+1)*(x+5)*(2*(x+2)+9)) * p4

end BallotTriangle

theorem OMA.solution : type_of% @OMA.S_oeis_a116363.main := BallotTriangle.solution_main
