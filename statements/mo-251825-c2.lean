-- corrects: mo-251825
import Mathlib

/-!
# Loewner monotonicity of a compressed diagonal expression

Source: https://mathoverflow.net/questions/251825
Credit: parent mo-251825 (@marcusbuffett) + @yhay81

The parent statement `mo-251825` stated strict positive definiteness `(T A d a - T A d b).PosDef`
for all `0 < b < a`, `Aᵀ A = 1`, and `d > 0`, which fails trivially when all entries of `d` are
equal (e.g. `d = fun _ => 1`, where `T A d a = 1` is constant in `a` and `T A d a - T A d b = 0`).

This corrected edition states Loewner monotonicity `(T A d a - T A d b).PosSemidef` for all
`0 < b < a`, `Aᵀ A = 1`, and `d > 0`.

Not covered: characterization of the equality cases where `T A d a - T A d b` is strictly
positive definite.
-/

namespace OMA.S_mo_251825_c2

noncomputable def T {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin m → ℝ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let D := Matrix.diagonal d
  let P := Matrix.diagonal fun i => (d i + a)⁻¹
  let B := A.transpose * D * P * A
  B * (A.transpose * P * D * P * A)⁻¹ * B

theorem main : ∀ (m n : ℕ) (hm : n < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.transpose * A = 1) (d : Fin m → ℝ) (hd : ∀ i, 0 < d i)
    (a b : ℝ) (hb : 0 < b) (hab : b < a),
    (T A d a - T A d b).PosSemidef := by
  sorry

end OMA.S_mo_251825_c2
