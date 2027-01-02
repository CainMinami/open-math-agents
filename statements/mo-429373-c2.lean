-- corrects: mo-429373
import Mathlib

/-!
# Automorphism group of the (n + 1)-dimensional Lorentz cone is the positive conformal Lorentz group

Source: https://mathoverflow.net/questions/429373
Credit: @yhay81

MathOverflow 429373 asks whether the automorphism group of a simple symmetric cone in a
finite-dimensional real vector space is a real algebraic group (more precisely, the
identity/positive component of the real points of a real algebraic group).

The parent statement `mo-429373` restricted the Lorentz-cone characterization to the single
3-dimensional case `Fin 3 → ℝ` (`n = 2`).

This corrected statement generalizes the characterization to the entire infinite family of
`(n + 1)`-dimensional Lorentz cones (`n ≥ 1`):
  `C_n = { v : Fin (n + 1) → ℝ | 0 < v 0 ∧ 0 < (v 0)^2 - ∑ i : Fin n, (v i.succ)^2 }`.
It states that for every `n ≥ 1`, a linear automorphism `g : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)`
preserves `C_n` (`∀ v, g v ∈ C_n ↔ v ∈ C_n`) if and only if `g` belongs to the orthochronous
conformal Lorentz group `CO⁺(1, n)`: there exists `c > 0` such that `lorentzQ n (g v) = c * lorentzQ n v`
for all `v` and `0 < g (Pi.single 0 1) 0`.

Not covered: the other families of simple symmetric cones (positive definite Hermitian matrices
over `ℝ`, `ℂ`, `ℍ`, and the 27-dimensional Albert cone over `𝕆`) are not formalized here.
-/

namespace OMA.S_mo_429373_c2

/-- The Lorentz quadratic form `Q(v) = v_0^2 - ∑_{i=1}^n v_i^2` on `ℝ^{n+1}`. -/
def lorentzQ (n : ℕ) (v : Fin (n + 1) → ℝ) : ℝ :=
  (v 0) ^ 2 - ∑ i : Fin n, (v i.succ) ^ 2

/-- The open future Lorentz cone `C_n = { v ∈ ℝ^{n+1} | v_0 > 0 ∧ Q(v) > 0 }`. -/
def lorentzCone (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  { v | 0 < v 0 ∧ 0 < lorentzQ n v }

/-- For every `n ≥ 1`, the linear automorphism group of the `(n + 1)`-dimensional Lorentz cone
is precisely the positive-time-orientation component of the real algebraic conformal Lorentz
group `CO(1, n)`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∀ g : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ),
        (∀ v, g v ∈ lorentzCone n ↔ v ∈ lorentzCone n) ↔
        (∃ c : ℝ, 0 < c ∧ (∀ v, lorentzQ n (g v) = c * lorentzQ n v) ∧
          0 < g (Pi.single 0 1) 0) := by
  sorry

end OMA.S_mo_429373_c2
