import OMAStatements.S_oeis_a190163

open PowerSeries

noncomputable abbrev pA : PowerSeries ℚ := (1 - 5 * X + 7 * X ^ 2 - 3 * X ^ 3 + 5 * X ^ 4 - 7 * X ^ 5 + 2 * X ^ 6 : ℚ⟦X⟧)
noncomputable abbrev pB : PowerSeries ℚ := (X - 4 * X ^ 2 + 4 * X ^ 3 - 2 * X ^ 4 + 4 * X ^ 5 - 4 * X ^ 6 + X ^ 7 : ℚ⟦X⟧)
noncomputable abbrev pC : PowerSeries ℚ := 2 * pB

-- Problem: A190163: Number of subwords of type dh^ju (j>=1), where u=(1,1), h=(1,0), and d=(1,-1), in all peakless Motzkin paths of length n (can be easily expressed using RNA secondary structure terminology).
-- Upstream: formal-conjectures statements/oeis-a190163.lean:0 (declaration OMA.S_oeis_a190163.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The generating function G satisfies a polynomial equation Phi(x, G) = 0. Differentiating it
repeatedly expresses the derivatives of G through G, with the partial derivative of Phi in G as
denominator. Substituting into the differential operator read off the recurrence and reducing
modulo Phi gives a polynomial identity, so the operator maps G to a polynomial rho. The
recurrence is the coefficient of a power of x in that equation, beyond the degree of rho. -/

namespace A190163Aux

open PowerSeries

lemma cnum (n : ℕ) [n.AtLeastTwo] :
    constantCoeff (OfNat.ofNat n : ℚ⟦X⟧) = (OfNat.ofNat n : ℚ) := map_ofNat constantCoeff n

lemma dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma key (G : ℚ⟦X⟧)
    (hP : (-X ^ 7 : ℚ⟦X⟧) + pA * G + pB * G ^ 2 = 0)
    (h0 : constantCoeff G = (0 : ℚ)) :
    (-4 * X ^ 2 + 13 * X ^ 3 - 7 * X ^ 4 + 5 * X ^ 5 - 13 * X ^ 6 + 7 * X ^ 7 - X ^ 8) * derivative ℚ (derivative ℚ G) + (20 * X - 46 * X ^ 2 + 17 * X ^ 3 - 6 * X ^ 4 - 14 * X ^ 5 + 13 * X ^ 6 - 2 * X ^ 7) * derivative ℚ G + (28 - 44 * X + 35 * X ^ 2 - 11 * X ^ 3 + 7 * X ^ 4) * G =
      0 := by
  have hd1 := congrArg (derivative ℚ) hP
  simp only [pA,pB,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,map_add,map_sub,
    map_neg,map_zero,Derivation.map_one_eq_zero,derivative_X,dnum,
    mul_one,mul_zero,add_zero,Nat.cast_ofNat,Nat.reduceSub] at hd1
  have hd2 := congrArg (derivative ℚ) hd1
  simp only [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,map_add,map_sub,
    map_neg,map_zero,Derivation.map_one_eq_zero,derivative_X,dnum,
    mul_one,mul_zero,add_zero,Nat.cast_ofNat,Nat.reduceSub] at hd2
  have hPG : pA + pC * G ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp [pA, pC, h0] at h'
  apply mul_left_cancel₀ (pow_ne_zero 3 hPG)
  rw [mul_zero]
  simp only [pA,pB,pC] at *
  linear_combination (-2 * G ^ 2 * X ^ 2 * (X - 1) ^ 5 * (X ^ 2 - 3 * X + 1) ^ 2 * (X ^ 2 + X + 1) ^ 2 * (35 * X ^ 5 - 168 * X ^ 4 + 171 * X ^ 3 + 76 * X ^ 2 + 207 * X + 60) - 2 * G * X * (X - 1) ^ 4 * (2 * X - 1) * (X ^ 2 - 3 * X + 1) ^ 2 * (X ^ 2 + X + 1) ^ 2 * (35 * X ^ 5 - 168 * X ^ 4 + 171 * X ^ 3 + 76 * X ^ 2 + 207 * X + 60) - 7 * (X - 1) ^ 3 * (X ^ 2 - 3 * X + 1) ^ 2 * (X ^ 2 + X + 1) ^ 2 * (14 * X ^ 9 - 56 * X ^ 8 + 16 * X ^ 7 - 88 * X ^ 6 + 122 * X ^ 5 - 35 * X ^ 4 + 55 * X ^ 3 - 37 * X ^ 2 - 4 * X + 4) : ℚ⟦X⟧) * hP +
    (2 * G ^ 2 * X ^ 3 * (X - 1) ^ 4 * (X ^ 2 - 3 * X + 1) ^ 3 * (X ^ 2 + X + 1) ^ 3 * (17 * X ^ 2 - 75 * X + 52) + 2 * G * X ^ 2 * (X - 1) ^ 3 * (X ^ 2 - 3 * X + 1) ^ 3 * (X ^ 2 + X + 1) ^ 3 * (32 * X ^ 3 - 157 * X ^ 2 + 170 * X - 48) + 2 * (derivative ℚ G) * X ^ 3 * (X - 4) * (X - 1) ^ 4 * (X ^ 2 - 3 * X + 1) ^ 3 * (X ^ 2 + X + 1) ^ 3 * (2 * G * X ^ 2 - 2 * G * X + 2 * X - 1) + X * (X - 1) ^ 3 * (X ^ 2 - 3 * X + 1) ^ 2 * (X ^ 2 + X + 1) ^ 2 * (14 * X ^ 9 - 56 * X ^ 8 + 40 * X ^ 7 - 256 * X ^ 6 + 440 * X ^ 5 - 191 * X ^ 4 + 265 * X ^ 3 - 337 * X ^ 2 + 146 * X - 20) : ℚ⟦X⟧) * hd1 +
    (-X ^ 2 * (X - 4) * (X - 1) ^ 3 * (X ^ 2 - 3 * X + 1) ^ 3 * (X ^ 2 + X + 1) ^ 3 * (2 * G * X ^ 2 - 2 * G * X + 2 * X - 1) ^ 2 : ℚ⟦X⟧) * hd2

end A190163Aux

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a190163.main := by
  intro T G hT hG n hn
  have hN1 : (1 - X - X ^ 2 * T ^ 2 + X ^ 3 * T ^ 2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp [] at h'
  have hM : ((-1 : PowerSeries ℚ) * X ^ 14) * ((1 - X - X ^ 2 * T ^ 2 + X ^ 3 * T ^ 2) ^ 2 * ((-X ^ 7 : PowerSeries ℚ) + pA * G + pB * G ^ 2)) = 0 := by
    simp only [pA, pB] at *
    linear_combination (T ^ 6 * X ^ 23 * (X - 1) ^ 2 * (X ^ 2 - 3 * X + 1) * (X ^ 2 + X + 1) - T ^ 5 * X ^ 21 * (X - 1) ^ 2 * (X ^ 2 - 3 * X + 1) * (X ^ 2 + X + 1) * (3 * X ^ 2 + X - 1) + T ^ 4 * X ^ 21 * (X - 1) ^ 2 * (X ^ 2 - 3 * X + 1) * (X ^ 2 + X + 1) * (3 * X ^ 2 + 2 * X - 2) - T ^ 3 * X ^ 19 * (X - 1) ^ 3 * (X + 1) * (X ^ 2 - 3 * X + 1) * (X ^ 2 + X - 1) * (X ^ 2 + X + 1) - T ^ 2 * X ^ 19 * (X - 1) ^ 2 * (X ^ 6 - 5 * X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 + 4 * X - 1) - T * X ^ 21 * (X - 1) ^ 2 * (X ^ 2 - X + 1) - X ^ 21 * (X - 1) ^ 2) * hT +
      (-X ^ 14 * (X - 1) ^ 2 * (X ^ 2 - 3 * X + 1) * (X ^ 2 + X + 1) * (G * T ^ 2 * X ^ 4 - G * T ^ 2 * X ^ 3 - G * X ^ 2 + G * X + T ^ 4 * X ^ 6 - 2 * T ^ 3 * X ^ 6 + T ^ 2 * X ^ 6 + 2 * T ^ 2 * X ^ 3 - T ^ 2 * X ^ 2 - 2 * X + 1)) * hG
  have hLne : ((-1 : PowerSeries ℚ) * X ^ 14) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 14 X_ne_zero)
  have hP : (-X ^ 7 : PowerSeries ℚ) + pA * G + pB * G ^ 2 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hM).resolve_left hLne)).resolve_left (pow_ne_zero 2 hN1)
  have h0c : constantCoeff G = (0 : ℚ) := by
    have h := congrArg constantCoeff hG
    simpa using h
  have e := congrArg (coeff n) (A190163Aux.key G hP h0c)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases m with _|_|m <;>
    simp (disch := omega) [add_mul,sub_mul,mul_assoc,← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul',coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero] <;>
    linear_combination e
