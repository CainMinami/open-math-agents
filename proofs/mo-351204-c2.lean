import OMAStatements.S_mo_351204_c2
import Mathlib

namespace X6_351204

open Matrix

theorem fin2 : ∀ a b c d e f g h : ZMod 2, a * d - b * c = 1 → e * h - f * g = 1 →
    ((a * e + b * g) * d + (a * f + b * h) * -c) * h + ((a * e + b * g) * -b + (a * f + b * h) * a) * -g +
      (((c * e + d * g) * d + (c * f + d * h) * -c) * -f + ((c * e + d * g) * -b + (c * f + d * h) * a) * e) ≠ 0 ∨
    (((a * e + b * g) * d + (a * f + b * h) * -c) * -f + ((a * e + b * g) * -b + (a * f + b * h) * a) * e = 0 ∧
     ((c * e + d * g) * d + (c * f + d * h) * -c) * h + ((c * e + d * g) * -b + (c * f + d * h) * a) * -g = 0) := by
  decide

theorem entries (A B : SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    ((A * B * A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j =
      ((A : Matrix (Fin 2) (Fin 2) ℤ) * B * adjugate (A : Matrix (Fin 2) (Fin 2) ℤ) *
        adjugate (B : Matrix (Fin 2) (Fin 2) ℤ)) i j := by
  simp [SpecialLinearGroup.coe_inv]

theorem noNegOne {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A B : SpecialLinearGroup (Fin 2) R)
    (h : ((A * B * A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = -1) : False := by
  have hc : A * B * A⁻¹ * B⁻¹ = -1 := Subtype.ext (by rw [h]; simp [SpecialLinearGroup.coe_neg])
  have hg : A * B = -(B * A) := by
    have : A * B = (A * B * A⁻¹ * B⁻¹) * (B * A) := by group
    rw [this, hc]; simp
  have hAB : (A : Matrix (Fin 2) (Fin 2) R) * B = -((B : Matrix (Fin 2) (Fin 2) R) * A) := by
    have := congrArg (fun X : SpecialLinearGroup (Fin 2) R => (X : Matrix (Fin 2) (Fin 2) R)) hg
    simpa [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg] using this
  have key2 : ∀ X Y : Matrix (Fin 2) (Fin 2) R, X.det = 1 → X * Y = -(Y * X) → trace Y = 0 := by
    intro X Y hX hXY
    have e : X * Y * adjugate X = -Y := by
      rw [hXY, neg_mul, Matrix.mul_assoc, mul_adjugate, hX, one_smul, Matrix.mul_one]
    have t := congrArg trace e
    rw [trace_mul_cycle, adjugate_mul, hX, one_smul, Matrix.one_mul, trace_neg] at t
    have h2 : (2 : R) * trace Y = 0 := by linear_combination t
    simpa using h2
  have t1 : trace (B : Matrix (Fin 2) (Fin 2) R) = 0 := key2 _ _ A.2 hAB
  have t2 : trace (A : Matrix (Fin 2) (Fin 2) R) = 0 :=
    key2 _ _ B.2 (by rw [hAB, neg_neg])
  have dA := A.2; have dB := B.2
  rw [det_fin_two] at dA dB
  rw [trace_fin_two] at t1 t2
  have h00 := congrFun (congrFun hAB 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  set a := (A : Matrix (Fin 2) (Fin 2) R) 0 0
  set b := (A : Matrix (Fin 2) (Fin 2) R) 0 1
  set c := (A : Matrix (Fin 2) (Fin 2) R) 1 0
  set d := (A : Matrix (Fin 2) (Fin 2) R) 1 1
  set e := (B : Matrix (Fin 2) (Fin 2) R) 0 0
  set f := (B : Matrix (Fin 2) (Fin 2) R) 0 1
  set g := (B : Matrix (Fin 2) (Fin 2) R) 1 0
  set k := (B : Matrix (Fin 2) (Fin 2) R) 1 1
  have hd : d = -a := by linear_combination t2
  have hk : k = -e := by linear_combination t1
  rw [hd] at dA; rw [hk] at dB
  have key : (b * g - c * f) ^ 2 + 4 * (1 + a ^ 2 + e ^ 2) = 0 := by
    linear_combination (b * g + c * f - 2 * a * e) * h00 + 4 * f * g * dA - 4 * (a ^ 2 + 1) * dB
  nlinarith [sq_nonneg (b * g - c * f), sq_nonneg a, sq_nonneg e]

end X6_351204

open X6_351204 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_351204_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B
    have dA := A.2; have dB := B.2
    rw [det_fin_two] at dA dB
    have hm : ((A * B : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = A * B :=
      Matrix.SpecialLinearGroup.coe_mul A B
    rw [hm]
    simp only [trace_fin_two, entries]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination
      (((B : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (B : Matrix (Fin 2) (Fin 2) ℤ) 1 1) ^ 2 - 2 *
        ((B : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (B : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
          (B : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (B : Matrix (Fin 2) (Fin 2) ℤ) 1 0)) * dA +
      (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1) ^ 2 - 2) * dB
  · rintro A B M rfl
    have dA := A.2; have dB := B.2
    rw [det_fin_two] at dA dB
    simp only [trace_fin_two, entries]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, head_cons, head_fin_const]
    have cA := congrArg (Int.cast : ℤ → ZMod 2) dA
    have cB := congrArg (Int.cast : ℤ → ZMod 2) dB
    push_cast at cA cB
    have h := fin2 _ _ _ _ _ _ _ _ cA cB
    rw [← Int.not_even_iff_odd]
    have hz : ∀ x : ℤ, (2 ∣ x) ↔ ((x : ZMod 2) = 0) := fun x =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).symm
    simp only [even_iff_two_dvd, hz]
    push_cast
    exact h
  · rintro ⟨A, B, h⟩; exact noNegOne A B h
  · rintro ⟨A, B, h⟩; exact noNegOne A B h
