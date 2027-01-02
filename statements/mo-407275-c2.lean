-- corrects: mo-407275
import Mathlib

/-!
An Akbulut cork with a simple equation?, https://mathoverflow.net/questions/407275
Credit: @pankajarm
Background result on one candidate surface; it does not decide whether a cork arises. A cork is compact with boundary, so
it can only be compared with an affine surface through its interior. The surface is `S = {P = 0}` in `ℂ³`, with `P` of
degree 5 equal to `((xz+1)³ - (yz+1)² - z)/z`; it is the member `k = 3`, `l = 2` of tom Dieck and Petrie's family
`((xz+1)^k - (yz+1)^l)/z = 1`. `main` proves: (1) `S` is path connected, closed in `ℂ³` and not compact, so it has the
first property needed of the interior of a contractible manifold and is itself never a cork; (2) `S` is nonsingular (at
each point some partial derivative of `P` is nonzero); (3) `z P = (xz+1)³ - (yz+1)² - z`, the slice `z = 0` of `S` is the
line `3x - 2y = 1`, and `(x,y,z) ↦ (xz+1, yz+1)` maps the part `z ≠ 0` bijectively onto the complement of the cuspidal
cubic `a³ = b²` in `ℂ²`.
Contractibility of `S` (known, by tom Dieck and Petrie) is not proved here, and whether `S`, or any affine surface, is
diffeomorphic to the interior of an Akbulut cork is not settled here.
-/

namespace OMA.S_mo_407275_c2

open MvPolynomial

/-- The polynomial `((xz+1)³ - (yz+1)² - z)/z`, with `x = X 0`, `y = X 1`, `z = X 2`. -/
noncomputable def P : MvPolynomial (Fin 3) ℂ :=
  X 0 ^ 3 * X 2 ^ 2 + 3 * X 0 ^ 2 * X 2 + 3 * X 0 - X 1 ^ 2 * X 2 - 2 * X 1 - 1

/-- The affine surface `P = 0` in `ℂ³`. -/
def S : Set (Fin 3 → ℂ) := {v | eval v P = 0}

theorem main :
    (IsPathConnected S ∧ IsClosed S ∧ ¬ IsCompact S) ∧
    (∀ v ∈ S, ∃ i, eval v (pderiv i P) ≠ 0) ∧
    X 2 * P = (X 0 * X 2 + 1) ^ 3 - (X 1 * X 2 + 1) ^ 2 - X 2 ∧
    (∀ x y : ℂ, ![x, y, 0] ∈ S ↔ 3 * x - 2 * y = 1) ∧
    Set.BijOn (fun v : Fin 3 → ℂ => (v 0 * v 2 + 1, v 1 * v 2 + 1))
      {v | v ∈ S ∧ v 2 ≠ 0} {p : ℂ × ℂ | p.1 ^ 3 ≠ p.2 ^ 2} := by sorry

end OMA.S_mo_407275_c2
