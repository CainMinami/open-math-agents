import OMAStatements.S_oeis_a073155
import Mathlib
open PowerSeries OMA.S_oeis_a073155

noncomputable abbrev D := d⁄dX ℚ

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  simp [q]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a073155.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (X + 2 * X ^ 2 + X ^ 3 + (-X - 2 * X ^ 2 - X ^ 3) * S) * (2 + 8 * X + 12 * X ^ 2 + 8 * X ^ 3 + 2 * X ^ 4)⁻¹ with e
  have q : 4 * D A * X - 12 * D A * X ^ 2 - 48 * D A * X ^ 3 - 48 * D A * X ^ 4 - 16 * D A * X ^ 5 - 4 * A + 28 * A * X + 56 * A * X ^ 2 + 40 * A * X ^ 3 + 8 * A * X ^ 4 =
      4 * X ^ 2 + 12 * X ^ 3 := mul_left_cancel₀ (a := ((1 + X) ^ 5 : ℚ⟦X⟧)) (fun z => by simpa using congrArg constantCoeff z) (by
    have h := o S (-X - 2 * X ^ 2 - X ^ 3) (A * (2 + 8 * X + 12 * X ^ 2 + 8 * X ^ 3 + 2 * X ^ 4) - (X + 2 * X ^ 2 + X ^ 3)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h
    linear_combination (-1) * h)
  have c := congrArg (coeff (k + 6)) q
  simp [coeff_mul_X_pow', coeff_derivative, ← map_ofNat C] at c ⊢
  linear_combination 1 / 4 * c
