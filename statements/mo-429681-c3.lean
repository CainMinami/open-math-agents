-- corrects: mo-429681-c2
import Mathlib

/-!
# Modularity of rational powers of Jacobi's theta function

Source: https://mathoverflow.net/questions/429681

`mo-429681-c2` only established a denominator bound for the formal square root of a power series
with constant term `1` and even higher integer coefficients. It did not address either of the two
questions actually asked in the source:
1. Whether the formal square root `θ(z)^(1/2) = (1 + 2q + 2q^4 + 2q^9 + ⋯)^(1/2)` defines a
   modular form of weight `1/4` for a discrete subgroup `Γ ≤ SL₂(ℤ)` (with an explicit automorphy
   factor and multiplier system).
2. Whether this extends to arbitrary rational weights via `θ(z)^(2p/q)` for weight `p/q`.

This corrected statement answers both questions completely on the congruence subgroup `Γ₀(4) ≤ SL₂(ℤ)`
using the principal-branch automorphy factor `j_r(γ, z) = (c z + d)^r` and unitary finite-order
multiplier systems:

- For every rational weight `r : ℚ` (including `r = 1/4`, where `2r = 1/2` gives `θ^(1/2)`),
  the formal power series `Θ(X) = 1 + 2 ∑_{m ≥ 1} X^(m^2) ∈ ℚ[[X]]` admits a unique formal power
  `B_r ∈ ℚ[[X]]` with constant term `1` satisfying the defining power relation for `Θ^(2r)`
  (for `r = 1/4`, this is `B_(1/4)^2 = Θ`).
- For every `z ∈ ℍ`, the `q`-series `∑_{n ≥ 0} (B_r)_n e^(2πi n z)` converges to a nonvanishing
  holomorphic function `f_r : ℍ → ℂ` satisfying the corresponding analytic power relation with
  `θ(z) = ∑_{n ∈ ℤ} e^(2πi n^2 z) = jacobiTheta (2 * z)`.
- There exists a unitary finite-order multiplier system `v : Γ₀(4) → ℂ` of weight `r` (with
  `‖v γ‖ = 1`, `(v γ)^(2 * r.den) = 1`, and the weight-`r` cocycle identity) such that
  `f_r (γ • z) = v γ * j_r(γ, z) * f_r z` for all `γ ∈ Γ₀(4)` and `z ∈ ℍ`.
- Furthermore, `f_r` is holomorphic (bounded) at every cusp of `SL₂(ℤ)` — hence a holomorphic
  modular form of weight `r` on `Γ₀(4)` with multiplier system `v` — if and only if `0 ≤ r`
  (for `r < 0`, `f_r` has a pole at the cusp `1/2`, where `θ` vanishes to order `1/4`).
-/

namespace OMA.S_mo_429681_c3

open scoped UpperHalfPlane MatrixGroups Manifold

/-- The formal `q`-series `Θ(X) = 1 + 2 ∑_{m ≥ 1} X^(m^2) ∈ ℚ[[X]]` of Jacobi's theta function. -/
def formalTheta : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n = 0 then 1 else if Nat.sqrt n * Nat.sqrt n = n then 2 else 0

/-- `B ∈ ℚ[[X]]` is the formal `q`-series `Θ^(2r)` with constant term `1`.
Writing `2r = a / d` in lowest terms (`d = (2r).den > 0`), this requires `B^d = Θ^a` if `a ≥ 0`
and `B^d * Θ^(-a) = 1` if `a < 0`. For `r = 1/4`, `2r = 1/2` gives `B^2 = formalTheta`. -/
def IsFormalThetaPow (r : ℚ) (B : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff B = 1 ∧
  if 0 ≤ (2 * r).num then
    B ^ (2 * r).den = formalTheta ^ (2 * r).num.toNat
  else
    B ^ (2 * r).den * formalTheta ^ (-(2 * r).num).toNat = 1

/-- Jacobi's theta function `θ(z) = ∑_{n ∈ ℤ} exp(2πi n^2 z) = jacobiTheta (2 * z)` on `ℍ`. -/
noncomputable def thetaFun (z : ℍ) : ℂ :=
  jacobiTheta (2 * (z : ℂ))

/-- The principal-branch weight-`r` automorphy factor `j_r(γ, z) = (c z + d)^r`. -/
noncomputable def automorphyFactor (r : ℚ) (γ : SL(2, ℤ)) (z : ℍ) : ℂ :=
  ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ (r : ℂ)

/-- A unitary finite-order multiplier system of rational weight `r` on a subgroup `Γ ≤ SL₂(ℤ)`
for the principal-branch automorphy factor `j_r`. -/
def IsMultiplierSystem (Γ : Subgroup SL(2, ℤ)) (r : ℚ) (v : Γ → ℂ) : Prop :=
  (∀ γ : Γ, ‖v γ‖ = 1) ∧
  (∀ γ : Γ, v γ ^ (2 * r.den) = 1) ∧
  (∀ γ₁ γ₂ : Γ, ∀ z : ℍ,
    v (γ₁ * γ₂) * automorphyFactor r ((γ₁ * γ₂ : Γ) : SL(2, ℤ)) z =
      v γ₁ * v γ₂ *
        automorphyFactor r (γ₁ : SL(2, ℤ)) ((γ₂ : SL(2, ℤ)) • z) *
        automorphyFactor r (γ₂ : SL(2, ℤ)) z)

/-- `f : ℍ → ℂ` is bounded at every cusp of `SL₂(ℤ)` in weight `r`. -/
def IsBoundedAtAllCusps (r : ℚ) (f : ℍ → ℂ) : Prop :=
  ∀ α : SL(2, ℤ),
    UpperHalfPlane.IsBoundedAtImInfty (fun z : ℍ => (automorphyFactor r α z)⁻¹ * f (α • z))

theorem main :
    ∀ r : ℚ,
      (∃! B : PowerSeries ℚ, IsFormalThetaPow r B) ∧
      ∀ B : PowerSeries ℚ, IsFormalThetaPow r B →
        ∃ (f : ℍ → ℂ) (v : CongruenceSubgroup.Gamma0 4 → ℂ),
          (∀ z : ℍ,
            HasSum (fun n : ℕ => ((PowerSeries.coeff n B : ℚ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * n * (z : ℂ))) (f z)) ∧
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
          (∀ z : ℍ, f z ≠ 0) ∧
          (∀ z : ℍ,
            if 0 ≤ (2 * r).num then
              f z ^ (2 * r).den = thetaFun z ^ (2 * r).num.toNat
            else
              f z ^ (2 * r).den * thetaFun z ^ (-(2 * r).num).toNat = 1) ∧
          IsMultiplierSystem (CongruenceSubgroup.Gamma0 4) r v ∧
          (∀ (γ : CongruenceSubgroup.Gamma0 4) (z : ℍ),
            f ((γ : SL(2, ℤ)) • z) =
              v γ * automorphyFactor r (γ : SL(2, ℤ)) z * f z) ∧
          (IsBoundedAtAllCusps r f ↔ 0 ≤ r) := by sorry

end OMA.S_mo_429681_c3
