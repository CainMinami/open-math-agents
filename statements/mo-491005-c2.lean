-- corrects: mo-491005
import Mathlib

/-! https://mathoverflow.net/questions/491005
Zero-based indexing, with at least one interior row between the two four-row closures. -/
namespace OMA.S_mo_491005_c2
open Matrix
open scoped Matrix.Norms.Operator

noncomputable def diagA (k : ℕ) : ℝ :=
  if k = 0 then 8 else if k = 1 then 37/8 else if k = 2 then 144/37
  else if k = 3 then 15/4 else 4

noncomputable def A (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
  (if i = j then diagA (min i.val i.rev.val) else 0) +
  (if 4 ≤ i.val ∧ j.val + 1 = i.val then 1 else 0) +
  (if 4 ≤ i.rev.val ∧ i.val + 1 = j.val then 1 else 0)

noncomputable def pulse (k r : ℕ) (x : ℝ) : ℝ := if r = k then x else 0

/-- Column k of the left boundary closure, evaluated at row r. -/
noncomputable def leftB (k r : ℕ) : ℝ :=
  if k = 0 then pulse 0 r (-12) + pulse 1 r (27/2) + pulse 2 r (-276/37) + pulse 3 r 3
  else if k = 1 then pulse 0 r (-3) + pulse 1 r (-15/8) + pulse 2 r (174/37) + pulse 3 r (-3/2)
  else if k = 2 then pulse 1 r (-3) + pulse 2 r (12/37) + pulse 3 r 3
  else pulse 2 r (-3) + pulse 3 r (3/4) + pulse 4 r 3

noncomputable def B (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
  if j.val < 4 then leftB j.val i.val
  else if j.rev.val < 4 then -leftB j.rev.val i.rev.val
  else pulse (j.val - 1) i.val (-3) + pulse (j.val + 1) i.val 3

theorem main : ∀ (n : ℕ), 9 ≤ n → ∀ a b c d h δ : ℝ, 0 < h → 0 < δ →
    δ + |a * d / h ^ 2| * 21 ^ 2 + |b * d / h| * 21 ≤ |1 + c * d| →
    let X := ((A n)⁻¹ * B n).transpose
    let L : Matrix (Fin n) (Fin n) ℝ :=
      (1 + c * d) • 1 - (a * d / h ^ 2) • (X ^ 2) - (b * d / h) • X
    (∀ i, δ + ∑ j ∈ Finset.univ.erase i, |L i j| ≤ |L i i|) ∧
      IsUnit L ∧ ‖L⁻¹‖ ≤ 1 / δ := by sorry

end OMA.S_mo_491005_c2
