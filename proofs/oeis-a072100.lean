import OMAStatements.S_oeis_a072100
import Mathlib
open PowerSeries OMA.S_oeis_a072100

noncomputable abbrev D := d⁄dX ℚ

lemma o (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  simp [q]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a072100.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (X - 2 * X ^ 2 + (X) * S) * (2 - 6 * X + 4 * X ^ 2)⁻¹ with e
  have q : -4 * D A * X + 4 * D A * X ^ 2 + 16 * D A * X ^ 3 - 16 * D A * X ^ 4 + 4 * A + 8 * A * X - 24 * A * X ^ 2 =
      4 * X ^ 2 := mul_left_cancel₀ (a := (-1 + 2 * X : ℚ⟦X⟧)) (fun z => by simpa using congrArg constantCoeff z) (by
    have h := o S (X) (A * (2 - 6 * X + 4 * X ^ 2) - (X - 2 * X ^ 2)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h
    linear_combination h)
  have c := congrArg (coeff (k + 4)) q
  simp [coeff_mul_X_pow', coeff_derivative, ← map_ofNat C] at c ⊢
  linear_combination 1 / 4 * c
