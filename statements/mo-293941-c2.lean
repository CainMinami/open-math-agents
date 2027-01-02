-- corrects: mo-293941
import Mathlib

/-!
Numerical approximation of the ℓ_p surface area, https://mathoverflow.net/questions/293941
Credit: @pankajarm
Partial answer: the patch decomposition behind graph-patch integration of the unit `ℓ_p` sphere in `ℝ^{d+1}`,
`p ≥ 1`. For `z` on the sphere, "`z` lies in piece `k`" means `0 < |zᵢ| < |z_k|` for all `i ≠ k`. `main` proves:
(a) `z` lies in piece `k` iff the other absolute coordinates `x` form a point of `patch p` with `|z_k| = height p x`;
(b) distinct pieces are disjoint; (c) if no coordinate is `0` and the maximum of `|zᵢ|` is attained once, `z`
lies in some piece. The sign symmetry (`2^{d+1}` orthants), the area integral and error bounds for a numerical
method are not covered.
-/

namespace OMA.S_mo_293941_c2

open Real

/-- `1 - ∑ xᵢ^p`. -/
noncomputable def resid {d : ℕ} (p : ℝ) (x : Fin d → ℝ) : ℝ := 1 - ∑ i, (x i) ^ p

/-- The last coordinate on the sphere above `x`. -/
noncomputable def height {d : ℕ} (p : ℝ) (x : Fin d → ℝ) : ℝ := (resid p x) ^ (1 / p)

/-- Positive coordinates, all smaller than the last coordinate. -/
def patch {d : ℕ} (p : ℝ) : Set (Fin d → ℝ) :=
  {x | 0 < resid p x ∧ ∀ i, 0 < x i ∧ x i < height p x}

/-- `z` lies in the piece of the sphere where coordinate `k` is the strict, largest absolute value. -/
def piece {d : ℕ} (z : Fin (d + 1) → ℝ) (k : Fin (d + 1)) : Prop :=
  ∀ i, i ≠ k → 0 < |z i| ∧ |z i| < |z k|

theorem main : ∀ (d : ℕ) (p : ℝ), 1 ≤ p → ∀ z : Fin (d + 1) → ℝ, ∑ i, |z i| ^ p = 1 →
    (∀ k : Fin (d + 1), piece z k ↔
      ((fun i => |z (k.succAbove i)|) ∈ patch p ∧ |z k| = height p (fun i => |z (k.succAbove i)|))) ∧
    (∀ k k' : Fin (d + 1), piece z k → piece z k' → k = k') ∧
    ((∀ i, z i ≠ 0) → (∀ i j, (∀ l, |z l| ≤ |z i|) → (∀ l, |z l| ≤ |z j|) → i = j) →
      ∃ k, piece z k) := by sorry

end OMA.S_mo_293941_c2
