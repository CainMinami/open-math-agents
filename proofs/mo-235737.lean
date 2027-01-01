import OMAStatements.S_mo_235737
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Tactic.Module
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

-- A two-sided estimate used both for the inverse and for the mixed term.
private lemma bound {n : ℕ} {S F U Y : M n} (f : 0 ≤ F) (u : Uᴴ * U = 1)
    (e : Y = U * (S * F)) (h : IsSelfAdjoint Y) :
    0 ≤ ‖S‖ • F + Y ∧ 0 ≤ ‖S‖ • F - Y := by
  have l : CFC.abs Y ≤ ‖S‖ • F := by
    have t := star_left_conjugate_le_conjugate
      (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := S)) F
    have r : star Y * Y ≤ (‖S‖ • F) * (‖S‖ • F) := by
      rw [e, star_mul, star_eq_conjTranspose U, mul_assoc, ← mul_assoc Uᴴ, u, one_mul,
        star_mul, mul_assoc, ← mul_assoc (star S), Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        (IsSelfAdjoint.of_nonneg f).star_eq]
      rwa [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one, Matrix.smul_mul,
        (IsSelfAdjoint.of_nonneg f).star_eq, sq, mul_assoc] at t
    have a := CFC.sqrt_le_sqrt _ _ r
    rwa [CFC.sqrt_mul_self _ (smul_nonneg (norm_nonneg S) f)] at a
  constructor
  · apply le_trans _ (add_le_add_left l Y)
    rw [CFC.abs_add_self Y h]
    exact nsmul_nonneg (CFC.posPart_nonneg _) _
  · apply le_trans _ (sub_le_sub_right l Y)
    rw [CFC.abs_sub_self Y h]
    exact nsmul_nonneg (CFC.negPart_nonneg _) _

theorem OMA.solution : type_of% @OMA.S_mo_235737.main := by
  intro n _ A B U a b u v h
  let S := A + B
  have s : S.PosDef := a.add b
  have ai := (isUnit_iff_isUnit_det A).mp a.isUnit
  have si := (isUnit_iff_isUnit_det S).mp s.isUnit
  have d := mul_nonsing_inv S si
  have j := nonsing_inv_mul S si
  have i := mul_nonsing_inv A ai
  have f : 0 ≤ A⁻¹ - S⁻¹ := by
    have t := CStarAlgebra.inv_le_inv (a := a.isUnit.unit) (b := s.isUnit.unit)
      a.posSemidef.nonneg (le_add_of_nonneg_right b.posSemidef.nonneg)
    rwa [coe_units_inv, coe_units_inv, IsUnit.unit_spec, IsUnit.unit_spec, ← sub_nonneg] at t
  have r := (bound s.inv.posSemidef.nonneg (U := 1) (by simp)
    (S := S) (Y := 1) (by rw [d, one_mul]) (show star (1 : M n) = 1 from star_one _)).2
  let Y := A⁻¹ * (A * U * B) * A⁻¹
  have yh : IsSelfAdjoint Y := by
    change Yᴴ = Y
    unfold Y
    rw [conjTranspose_mul, conjTranspose_mul, h.eq, a.inv.isHermitian.eq, ← mul_assoc A⁻¹]
  have ey : Y = U * (S * (A⁻¹ - S⁻¹)) := by
    rw [mul_sub, d, show S * A⁻¹ = 1 + B * A⁻¹ by unfold S; rw [add_mul, i],
      add_sub_cancel_left]
    simp only [Y, ← mul_assoc, nonsing_inv_mul A ai, one_mul]
  obtain ⟨p,m⟩ := bound f u ey yh
  let W := A - A * S⁻¹ * A
  have w : B * S⁻¹ * B = B - W := by
    have x : A * S⁻¹ * B = W := by
      rw [show B = S - A by simp [S], mul_sub, mul_assoc A S⁻¹ S, j, mul_one]
    rw [← x, eq_sub_iff_add_eq, ← add_mul, ← add_mul, add_comm B A, d, one_mul]
  have y : A * Y * A = A * U * B := by
    unfold Y
    rw [← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, nonsing_inv_mul A ai, mul_one]
  have ww : A * (A⁻¹ - S⁻¹) * A = W := by rw [mul_sub, i, sub_mul, one_mul]
  have pp := star_left_conjugate_nonneg p A
  have mm := star_left_conjugate_nonneg m A
  rw [star_eq_conjTranspose, a.isHermitian.eq, mul_add, add_mul, Matrix.mul_smul,
    Matrix.smul_mul, y, ww] at pp
  rw [star_eq_conjTranspose, a.isHermitian.eq, mul_sub, sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, y, ww] at mm
  let K := Uᴴ * A * U + B
  have k := (a.posSemidef.conjTranspose_mul_mul_same U).add b.posSemidef
  have t : 0 ≤ ‖S‖ • K - K * K := by
    have ra := star_left_conjugate_nonneg r A
    have rb := star_left_conjugate_nonneg r B
    rw [star_eq_conjTranspose, a.isHermitian.eq, mul_sub, sub_mul, mul_one,
      Matrix.mul_smul, Matrix.smul_mul, show A * S⁻¹ * A = A - W from (sub_sub_cancel ..).symm] at ra
    rw [star_eq_conjTranspose, b.isHermitian.eq, mul_sub, sub_mul, mul_one,
      Matrix.mul_smul, Matrix.smul_mul, w] at rb
    have q := add_nonneg (add_nonneg (star_left_conjugate_nonneg ra U) rb)
      (smul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) (add_nonneg
        (star_left_conjugate_nonneg pp (U-1)) (star_left_conjugate_nonneg mm (U+1))))
    have z : B * (Uᴴ * A) = A * U * B := by
      simpa only [conjTranspose_mul, a.isHermitian.eq, b.isHermitian.eq] using h.eq
    refine q.trans_eq ?_
    simp only [K, star_sub, star_add, star_one, star_eq_conjTranspose, mul_add, add_mul,
      mul_sub, sub_mul, smul_sub, smul_add, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, one_mul, mul_assoc]
    rw [← mul_assoc U Uᴴ, v, one_mul, ← mul_assoc Uᴴ A U, ← mul_assoc B (Uᴴ * A), z]
    simp only [mul_assoc]
    module
  have l := CStarAlgebra.norm_le_norm_of_nonneg_of_le
    (show 0 ≤ K * K from (Commute.refl K).mul_nonneg k.nonneg k.nonneg) (sub_nonneg.mp t)
  rw [IsSelfAdjoint.norm_mul_self (x := K) k.1, norm_smul, Real.norm_of_nonneg (norm_nonneg S), sq] at l
  rw [IsSelfAdjoint.spectralRadius_eq_nnnorm (a := K) k.1,
    IsSelfAdjoint.spectralRadius_eq_nnnorm (a := S) s.1, ENNReal.coe_le_coe]
  change ‖K‖ ≤ ‖S‖
  exact le_of_not_gt fun g => (mul_lt_mul_of_pos_right g ((norm_nonneg S).trans_lt g)).not_ge l
