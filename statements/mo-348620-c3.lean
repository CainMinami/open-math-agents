-- corrects: mo-348620-c2
import Mathlib

/-!
# Explicit Weierstrass, Legendre, and Appell F₁ forms of the inverse Dixon elliptic integral
https://mathoverflow.net/questions/348620

Given the Dixon cubic `x ^ 3 + y ^ 3 - 3 * a * x * y = 1` with initial point `(0, 1)` and the
source's Weierstrass invariants `g₂(a) = a * (a ^ 3 - 8) / 12` and
`g₃(a) = (8 - 20 * a ^ 3 - a ^ 6) / 216`, the previous edition `mo-348620-c2` reduced
`∫ x in 0..z, 1 / ((y x) ^ 2 - a * x)` to a finite-endpoint Weierstrass integral only on the
initial real sheet `x < y` (excluding `z = 1` at `a = 0`, points beyond `x = y`, and complex
paths) while leaving the implicit branch `y(z)` in the endpoint.

This edition resolves those limitations by:
1. Directly inverting the source's Weierstrass parameterization of `sm(u, a)` and `cm(u, a)`
   via `(weierstrassP, weierstrassQ)`, valid over `ℂ` whenever `a ^ 3 ≠ -1`.
2. Explicitly eliminating the implicit branch function `y(z)` on the maximal real domain via
   the Cardano/Viète closed form `dixonY a z` and establishing its uniqueness.
3. Expressing the inverse Dixon integral on the full maximal real domain (including `z < 0`,
   the vertical tangent `z = 1` at `a = 0`, and points beyond the turning point `y = -1`) in
   terms of both the canonical inverse Weierstrass integral `℘⁻¹` and Legendre's incomplete
   elliptic integral of the first kind `F(φ, m)` across all real regimes (`a > -1`, `a < -1`,
   and the elementary degenerate case `a = -1`).
4. Expressing the complex path integral along any regular `C¹` curve on the Dixon cubic in
   terms of Appell's hypergeometric function `F₁(1/2; 1/2, 1/2; 3/2; ξ, η)`, together with
   its convergent double hypergeometric power series expansion on the bidisk `‖ξ‖ < 1, ‖η‖ < 1`.
-/

namespace OMA.S_mo_348620_c3
open Set Filter MeasureTheory
open scoped Topology

noncomputable def g₂ {K : Type*} [Field K] (a : K) : K :=
  a * (a ^ 3 - 8) / 12

noncomputable def g₃ {K : Type*} [Field K] (a : K) : K :=
  (8 - 20 * a ^ 3 - a ^ 6) / 216

noncomputable def weierstrassP {K : Type*} [Field K] (a x y : K) : K :=
  (a ^ 3 + 1) * x / (3 * (a * x - y + 1)) - a ^ 2 / 4

noncomputable def weierstrassQ {K : Type*} [Field K] (a x y : K) : K :=
  -((a ^ 3 + 1) * (y + 1)) / (3 * (a * x - y + 1))

noncomputable def realCbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3))

noncomputable def dixonZMax (a : ℝ) : ℝ :=
  (a ^ ((3 : ℝ) / 2) + Real.sqrt (a ^ 3 + 1)) ^ ((2 : ℝ) / 3)

noncomputable def dixonY (a z : ℝ) : ℝ :=
  let Δ := (1 - z ^ 3) ^ 2 - 4 * (a * z) ^ 3
  if 0 ≤ Δ then
    realCbrt ((1 - z ^ 3 + Real.sqrt Δ) / 2) +
    realCbrt ((1 - z ^ 3 - Real.sqrt Δ) / 2)
  else
    2 * Real.sqrt (a * z) *
      Real.cos (Real.arccos ((1 - z ^ 3) / (2 * (Real.sqrt (a * z)) ^ 3)) / 3)

noncomputable def dixonW (a z : ℝ) : ℝ :=
  weierstrassP a z (dixonY a z)

noncomputable def weierstrassInv (g₂ g₃ w : ℝ) : ℝ :=
  ∫ t in Ioi w, 1 / Real.sqrt (4 * t ^ 3 - g₂ * t - g₃)

noncomputable def legendreF (φ m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, 1 / Real.sqrt (1 - m * (Real.sin θ) ^ 2)

noncomputable def appellF1Half (ξ η : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1,
    (1 - ξ * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) * (1 - η * (u : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))

noncomputable def pochhammer (c : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => pochhammer c n * (c + n)

noncomputable def appellF1Series (a b₁ b₂ c ξ η : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ,
    pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
      ξ ^ p.1 * η ^ p.2

theorem main :
    (∀ a x y : ℂ, a ^ 3 ≠ -1 → a * x - y + 1 ≠ 0 →
      x ^ 3 + y ^ 3 - 3 * a * x * y = 1 →
      let p := weierstrassP a x y
      let q := weierstrassQ a x y
      q ^ 2 = 4 * p ^ 3 - g₂ a * p - g₃ a ∧
      -(2 * p + a ^ 2 / 2) / (q + a * p - (a ^ 3 + 4) / 12) = x ∧
      (q - a * p + (a ^ 3 + 4) / 12) / (q + a * p - (a ^ 3 + 4) / 12) = y) ∧
    (∀ a z : ℝ, a ≤ 0 ∨ z < dixonZMax a →
      dixonY a 0 = 1 ∧
      z ^ 3 + (dixonY a z) ^ 3 - 3 * a * z * dixonY a z = 1 ∧
      0 ≤ (dixonY a z) ^ 2 - a * z ∧
      (¬ (a = 0 ∧ z = 1) → 0 < (dixonY a z) ^ 2 - a * z) ∧
      (∀ y : ℝ → ℝ, y 0 = 1 → ContinuousOn y (uIcc 0 z) →
        (∀ x ∈ uIcc 0 z, x ^ 3 + (y x) ^ 3 - 3 * a * x * y x = 1) →
        ∀ x ∈ uIcc 0 z, y x = dixonY a x)) ∧
    (∀ z : ℝ,
      (∫ x in (0 : ℝ)..z, 1 / ((dixonY (-1) x) ^ 2 - (-1) * x)) =
        2 / Real.sqrt 3 * (Real.arctan ((2 * z - 1) / Real.sqrt 3) + Real.pi / 6)) ∧
    (∀ a : ℝ, -1 < a →
      (∃! e₁ : ℝ, 4 * e₁ ^ 3 - g₂ a * e₁ - g₃ a = 0) ∧
      ∀ e₁ : ℝ, 4 * e₁ ^ 3 - g₂ a * e₁ - g₃ a = 0 →
        let H := Real.sqrt (3 * e₁ ^ 2 - g₂ a / 4)
        let m := 1 / 2 - 3 * e₁ / (4 * H)
        0 < H ∧ 0 < m ∧ m < 1 ∧
        ∀ z : ℝ, a ≤ 0 ∨ z < dixonZMax a → z ≠ 0 →
          let φ₀ := Real.arccos ((dixonW a z - e₁ - H) / (dixonW a z - e₁ + H))
          let I := ∫ x in (0 : ℝ)..z, 1 / ((dixonY a x) ^ 2 - a * x)
          e₁ ≤ dixonW a z ∧
          (z < 0 →
            I = -weierstrassInv (g₂ a) (g₃ a) (dixonW a z) ∧
            I = -(legendreF φ₀ m / (2 * Real.sqrt H))) ∧
          (0 < z → -1 ≤ dixonY a z →
            I = weierstrassInv (g₂ a) (g₃ a) (dixonW a z) ∧
            I = legendreF φ₀ m / (2 * Real.sqrt H)) ∧
          (0 < z → dixonY a z < -1 →
            I = 2 * weierstrassInv (g₂ a) (g₃ a) e₁ - weierstrassInv (g₂ a) (g₃ a) (dixonW a z) ∧
            I = legendreF (2 * Real.pi - φ₀) m / (2 * Real.sqrt H))) ∧
    (∀ a : ℝ, a < -1 →
      (∃ e₁ e₂ e₃ : ℝ, e₃ < e₂ ∧ e₂ < e₁ ∧
        ∀ t : ℝ, 4 * t ^ 3 - g₂ a * t - g₃ a = 4 * (t - e₁) * (t - e₂) * (t - e₃)) ∧
      ∀ e₁ e₂ e₃ : ℝ, e₃ < e₂ → e₂ < e₁ →
        (∀ t : ℝ, 4 * t ^ 3 - g₂ a * t - g₃ a = 4 * (t - e₁) * (t - e₂) * (t - e₃)) →
        let m := (e₂ - e₃) / (e₁ - e₃)
        0 < m ∧ m < 1 ∧
        ∀ z : ℝ, z ≠ 0 →
          let φ₀ := Real.arcsin (Real.sqrt ((e₁ - e₃) / (dixonW a z - e₃)))
          let I := ∫ x in (0 : ℝ)..z, 1 / ((dixonY a x) ^ 2 - a * x)
          e₁ ≤ dixonW a z ∧
          (z < 0 →
            I = -weierstrassInv (g₂ a) (g₃ a) (dixonW a z) ∧
            I = -(legendreF φ₀ m / Real.sqrt (e₁ - e₃))) ∧
          (0 < z → -1 ≤ dixonY a z →
            I = weierstrassInv (g₂ a) (g₃ a) (dixonW a z) ∧
            I = legendreF φ₀ m / Real.sqrt (e₁ - e₃)) ∧
          (0 < z → dixonY a z < -1 →
            I = 2 * weierstrassInv (g₂ a) (g₃ a) e₁ - weierstrassInv (g₂ a) (g₃ a) (dixonW a z) ∧
            I = legendreF (Real.pi - φ₀) m / Real.sqrt (e₁ - e₃))) ∧
    (∀ (a e₁ e₂ e₃ : ℂ) (γx γy dx dy : ℝ → ℂ),
      a ^ 3 ≠ -1 →
      (∀ t : ℂ, 4 * t ^ 3 - g₂ a * t - g₃ a = 4 * (t - e₁) * (t - e₂) * (t - e₃)) →
      γx 0 = 0 → γy 0 = 1 → dx 0 ≠ 0 →
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γx (dx s) s ∧ HasDerivAt γy (dy s) s) →
      ContinuousOn dx (Icc (0 : ℝ) 1) → ContinuousOn dy (Icc (0 : ℝ) 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, (γx s) ^ 3 + (γy s) ^ 3 - 3 * a * γx s * γy s = 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, (γy s) ^ 2 - a * γx s ≠ 0) →
      (∀ s ∈ Ioc (0 : ℝ) 1, a * γx s - γy s + 1 ≠ 0) →
      (∀ s ∈ Ioc (0 : ℝ) 1,
        let w := weierstrassP a (γx s) (γy s)
        w - e₁ ∈ Complex.slitPlane ∧
        (∀ u ∈ Icc (0 : ℝ) 1, 1 - (e₂ - e₁) / (w - e₁) * (u : ℂ) ^ 2 ∈ Complex.slitPlane) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, 1 - (e₃ - e₁) / (w - e₁) * (u : ℂ) ^ 2 ∈ Complex.slitPlane)) →
      let w₁ := weierstrassP a (γx 1) (γy 1)
      let q₁ := weierstrassQ a (γx 1) (γy 1)
      let ξ₁ := (e₂ - e₁) / (w₁ - e₁)
      let η₁ := (e₃ - e₁) / (w₁ - e₁)
      let σ := -q₁ / (2 * (w₁ - e₁) ^ ((3 : ℂ) / 2) * (1 - ξ₁) ^ ((1 : ℂ) / 2) * (1 - η₁) ^ ((1 : ℂ) / 2))
      σ ^ 2 = 1 ∧
      (0 < (dx 0).re → σ = 1) ∧
      ((dx 0).re < 0 → σ = -1) ∧
      (∫ s in (0 : ℝ)..1, dx s / ((γy s) ^ 2 - a * γx s)) =
        σ * (w₁ - e₁) ^ (-(1 / 2 : ℂ)) * appellF1Half ξ₁ η₁) ∧
    (∀ ξ η : ℂ, ‖ξ‖ < 1 → ‖η‖ < 1 →
      appellF1Half ξ η = appellF1Series (1 / 2) (1 / 2) (1 / 2) (3 / 2) ξ η) := by
  sorry

end OMA.S_mo_348620_c3
