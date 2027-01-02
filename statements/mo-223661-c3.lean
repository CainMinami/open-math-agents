-- corrects: mo-223661-c2
import Mathlib

/-!
https://mathoverflow.net/questions/223661 asks for a relation between the 4D radial Zernike
polynomials `R_n^(l)(ρ)` and the 2D radial Zernike polynomials `R_n^(l)(ρ₁)`, `R_n^(l)(ρ₂)`
under the coordinate change `ρ₁ = ρ cos γ`, `ρ₂ = ρ sin γ` (`ρ² = ρ₁² + ρ₂²`, `0 ≤ γ ≤ π / 2`,
`0 ≤ ρ₁, ρ₂ ≤ 1`), after observing that the naive product `R_n^(l)(ρ) = R_n^(l)(ρ₁) R_n^(l)(ρ₂)`
appears to fail.

The definitions `poch`, `hyperCoeff`, `hyper`, `zernike4`, and `zernike2` are adapted from
`mo-223661-c2` (with an explicit `l ≤ n` guard added to avoid `ℕ` subtraction edge cases, and
fixing the source typo `ρ₁²` to `ρ₂²` in formula (3)). In `mo-223661-c2`, the expansion used only
the degenerate `α = 0` monomials `zernike2 j j` to rewrite `ρ^(l + 2k) = (ρ₁ cos γ + ρ₂ sin γ)^(l + 2k)`
inside the definition of `zernike4`.

This edition gives the complete relation between (1), (2), and (3):
1. The naive product identity `zernike4 n l ρ = zernike2 n l ρ₁ * zernike2 n l ρ₂` holds on the
   unit 4-ball (for `l ≤ n`, `Even (n - l)`) if and only if `n = 0 ∧ l = 0`.
2. For each fixed angular index `l`, the 2D radial Zernike polynomials `{zernike2 (l + 2a) l}`
   are orthonormal on `[0, 1]` with weight `ρ dρ`.
3. For every `l₁ + l₂ = l ≤ n` with `Even (n - l)` and `α = (n - l) / 2`, the product
   `zernike4 n l ρ * cos γ ^ l₁ * sin γ ^ l₂` expands in the full 2D orthonormal radial Zernike
   basis `{zernike2 (l₁ + 2a₁) l₁ ρ₁ * zernike2 (l₂ + 2a₂) l₂ ρ₂}` (`a₁ + a₂ ≤ α`) with explicit
   `ρ`- and `γ`-independent coefficients `zernike4To2Coeff n l₁ l₂ a₁ a₂`.
4. These expansion coefficients are uniquely determined even by equality on the unit 4-ball
   `0 ≤ ρ ≤ 1`, `0 ≤ γ ≤ π / 2`.
5. Summing over angular splits `l₁ + l₂ = l` with weights `C(l, l₁) cos γ ^ l₁ sin γ ^ l₂` yields
   the direct decomposition of `zernike4 n l ρ` itself in terms of 2D radial Zernike polynomials
   in `ρ₁` and `ρ₂` (with no `γ`-dependence when `l = 0`).
-/

namespace OMA.S_mo_223661_c3

noncomputable def poch (a : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (a + (i : ℝ))

noncomputable def hyperCoeff (a b c : ℝ) (k : ℕ) : ℝ :=
  poch a k * poch b k / (poch c k * (k.factorial : ℝ))

noncomputable def hyper (a b c x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), hyperCoeff a b c k * x ^ k

noncomputable def zernike4 (n l : ℕ) (ρ : ℝ) : ℝ :=
  if l ≤ n ∧ Even (n - l) then
    let α := (n - l) / 2
    let β := (n + l) / 2
    (-1 : ℝ) ^ α * Real.sqrt (2 * (n : ℝ) + 4) * (((β + 1).choose α : ℕ) : ℝ) *
      ρ ^ l * hyper (-(α : ℝ)) ((β : ℝ) + 2) ((l : ℝ) + 2) (ρ ^ 2) α
  else 0

noncomputable def zernike2 (n l : ℕ) (ρ : ℝ) : ℝ :=
  if l ≤ n ∧ Even (n - l) then
    let α := (n - l) / 2
    let β := (n + l) / 2
    (-1 : ℝ) ^ α * Real.sqrt (2 * (n : ℝ) + 2) * ((β.choose α : ℕ) : ℝ) *
      ρ ^ l * hyper (-(α : ℝ)) ((β : ℝ) + 1) ((l : ℝ) + 1) (ρ ^ 2) α
  else 0

noncomputable def zernike4To2Coeff (n l₁ l₂ a₁ a₂ : ℕ) : ℝ :=
  let l := l₁ + l₂
  if l ≤ n ∧ Even (n - l) ∧ a₁ + a₂ ≤ (n - l) / 2 then
    let α := (n - l) / 2
    let β := (n + l) / 2
    (-1 : ℝ) ^ α * Real.sqrt (2 * (n : ℝ) + 4) * (((β + 1).choose α : ℕ) : ℝ) *
      (Real.sqrt (2 * ((l₁ + 2 * a₁ : ℕ) : ℝ) + 2) / 2) *
      (Real.sqrt (2 * ((l₂ + 2 * a₂ : ℕ) : ℝ) + 2) / 2) *
      ∑ k ∈ Finset.Icc (a₁ + a₂) α,
        (poch (-(α : ℝ)) k * poch ((β : ℝ) + 2) k / poch ((l : ℝ) + 2) k) *
          ∑ j ∈ Finset.Icc a₁ (k - a₂),
            (((j + l₁).factorial : ℝ) /
              (((j - a₁).factorial : ℝ) * ((j + l₁ + a₁ + 1).factorial : ℝ))) *
            (((k - j + l₂).factorial : ℝ) /
              (((k - j - a₂).factorial : ℝ) * ((k - j + l₂ + a₂ + 1).factorial : ℝ)))
  else 0

theorem main :
    (∀ n l : ℕ, l ≤ n → Even (n - l) →
      ((∀ ρ γ : ℝ, 0 ≤ ρ → ρ ≤ 1 → 0 ≤ γ → γ ≤ Real.pi / 2 →
        zernike4 n l ρ = zernike2 n l (ρ * Real.cos γ) * zernike2 n l (ρ * Real.sin γ)) ↔
        n = 0 ∧ l = 0)) ∧
    (∀ l a b : ℕ,
      ∫ ρ in (0 : ℝ)..1, zernike2 (l + 2 * a) l ρ * zernike2 (l + 2 * b) l ρ * ρ =
        if a = b then 1 else 0) ∧
    (∀ n l l₁ l₂ : ℕ, l₁ + l₂ = l → l ≤ n → Even (n - l) →
      ∀ ρ γ ρ₁ ρ₂ : ℝ, ρ₁ = ρ * Real.cos γ → ρ₂ = ρ * Real.sin γ →
        zernike4 n l ρ * Real.cos γ ^ l₁ * Real.sin γ ^ l₂ =
          ∑ a₁ ∈ Finset.range ((n - l) / 2 + 1),
            ∑ a₂ ∈ Finset.range ((n - l) / 2 - a₁ + 1),
              zernike4To2Coeff n l₁ l₂ a₁ a₂ *
                zernike2 (l₁ + 2 * a₁) l₁ ρ₁ * zernike2 (l₂ + 2 * a₂) l₂ ρ₂) ∧
    (∀ n l l₁ l₂ : ℕ, l₁ + l₂ = l → l ≤ n → Even (n - l) →
      ∀ c : ℕ → ℕ → ℝ,
        (∀ ρ γ : ℝ, 0 ≤ ρ → ρ ≤ 1 → 0 ≤ γ → γ ≤ Real.pi / 2 →
          zernike4 n l ρ * Real.cos γ ^ l₁ * Real.sin γ ^ l₂ =
            ∑ a₁ ∈ Finset.range ((n - l) / 2 + 1),
              ∑ a₂ ∈ Finset.range ((n - l) / 2 - a₁ + 1),
                c a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ (ρ * Real.cos γ) *
                  zernike2 (l₂ + 2 * a₂) l₂ (ρ * Real.sin γ)) →
        ∀ a₁ a₂ : ℕ, a₁ + a₂ ≤ (n - l) / 2 → c a₁ a₂ = zernike4To2Coeff n l₁ l₂ a₁ a₂) ∧
    (∀ n l : ℕ, l ≤ n → ∀ ρ γ ρ₁ ρ₂ : ℝ,
      ρ₁ = ρ * Real.cos γ → ρ₂ = ρ * Real.sin γ →
      zernike4 n l ρ =
        if Even (n - l) then
          ∑ l₁ ∈ Finset.range (l + 1),
            ((l.choose l₁ : ℕ) : ℝ) * Real.cos γ ^ l₁ * Real.sin γ ^ (l - l₁) *
              ∑ a₁ ∈ Finset.range ((n - l) / 2 + 1),
                ∑ a₂ ∈ Finset.range ((n - l) / 2 - a₁ + 1),
                  zernike4To2Coeff n l₁ (l - l₁) a₁ a₂ *
                    zernike2 (l₁ + 2 * a₁) l₁ ρ₁ *
                    zernike2 ((l - l₁) + 2 * a₂) (l - l₁) ρ₂
        else 0) := by
  sorry

end OMA.S_mo_223661_c3
