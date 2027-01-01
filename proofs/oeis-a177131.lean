import OMAStatements.S_oeis_a177131

/-! The quadratic convolution determines an algebraic power series.
Differentiating a polynomial square identity gives a first-order linear
differential equation and hence the asserted coefficient recurrence. -/

namespace QuadraticA177130

open OMA.S_oeis_a177131 PowerSeries

private theorem prefixLength : ∀ n : ℕ, (aList n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [aList, prefixLength (n + 1)]

private theorem prefixCoefficient (n i : ℕ) (hi : i ≤ n) : (aList n).getD i 0 = a i := by
  induction n with
  | zero => obtain rfl : i = 0 := by omega
            rfl
  | succ n ih =>
    rcases hi.lt_or_eq with hs | rfl
    · rcases n with _ | n
      · obtain rfl : i = 0 := by omega
        rfl
      · simp_all [aList, prefixLength]
    · rfl

private theorem convRec (n : ℕ) : a (n + 2) = ∑ p ∈ Finset.range (n+2), a p * a (n+1-p) + 1 := by
  rw [a, aList]
  simp only [List.getD_append_right, prefixLength, le_refl, Nat.sub_self, List.getD_cons_zero, add_left_inj]
  exact Finset.sum_congr rfl fun p hp => by
    rw [prefixCoefficient _ _ (by simp at hp; omega), prefixCoefficient _ _ (by omega)]

-- Take finite differences before differentiating, as in the A177169 family.

end QuadraticA177130

open OMA.S_oeis_a177131 PowerSeries Finset QuadraticA177130

theorem OMA.solution : type_of% @OMA.S_oeis_a177131.main := by
  let A := mk a
  let F := 1 + 9*X + X*(A*A) - A
  let B := 1 - X - 2*X*(1-X)*A
  let G : ℤ⟦X⟧ := 1 - 6*X - 27*X^2 + 64*X^3 - 32*X^4
  have q : F-X*F = -X^2 := by
    ext (_|_|_|n) <;>
      simp [←map_ofNat C,-eq_intCast,F,A,convRec,show a 0 = 1 by rfl,
        show a 1 = 10 by rfl,coeff_mul _ (mk a),
        Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range] <;> ring
  have s : B*B = G := by
    unfold B G
    unfold F at q
    linear_combination 4*X*(1-X)*q
  have h : 2*G*d⁄dX ℤ B = d⁄dX ℤ G * B := by rw [←s];simp;ring
  have de : (X-6*X^2-27*X^3+64*X^4-32*X^5)*d⁄dX ℤ A+
      (1-4*X+5*X^2)*A = 1+16*X-32*X^2+16*X^3 := by
    apply mul_left_cancel₀ (show ((4 : ℤ⟦X⟧)*(1-X)) ≠ 0 from fun z => by simpa [map_ofNat] using congrArg constantCoeff z)
    simp only [B,G,map_sub,map_add,derivative_pow,Derivation.map_one_eq_zero,derivative_X,
      Derivation.leibniz,smul_eq_mul,←map_ofNat C,derivative_C] at h
    norm_num at h
    linear_combination -h
  intro n hn
  by_cases hsmall : n < 5
  · interval_cases n <;> decide +kernel
  have z := congrArg (coeff n) de
  obtain ⟨k,rfl⟩ : ∃ k, n=k+5 := ⟨n-5,by omega⟩
  simp [A,←map_ofNat C,add_mul,sub_mul,mul_assoc,coeff_X_pow_mul',coeff_derivative,
    coeff_X_pow,-eq_intCast] at z ⊢
  linear_combination z
