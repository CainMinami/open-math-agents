import OMAStatements.S_oeis_a061639
import Mathlib
open PowerSeries OMA.S_oeis_a061639

noncomputable abbrev D := d⁄dX ℚ

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  simp [q]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a061639.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (1 + X + X ^ 2 - S) * (2 + 2 * X + 2 * X ^ 2)⁻¹ with e
  have q : -4 * D A + 8 * D A * X + 20 * D A * X ^ 2 + 24 * D A * X ^ 3 + 12 * D A * X ^ 4 - 8 * A - 16 * A * X =
      -4 - 8 * X := mul_left_cancel₀ (a := (1 + X + X ^ 2 : ℚ⟦X⟧)) (fun z => by simpa using congrArg constantCoeff z) (by
    have h := o S (-1) (A * (2 + 2 * X + 2 * X ^ 2) - (1 + X + X ^ 2)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h
    linear_combination h)
  have c := congrArg (coeff (k + 3)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative, ← map_ofNat C] at c ⊢ <;> linear_combination -1 / 4 * c
