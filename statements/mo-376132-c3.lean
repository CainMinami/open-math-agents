-- corrects: mo-376132-c2
import Mathlib

/-!
A sharp `C^{1,1} ∩ H₀¹` counterexample to the elliptic two-phase question from
https://mathoverflow.net/questions/376132 in dimension one.

The source asks whether, for a smooth bounded domain `Ω ⊂ ℝ^N`, an open subset
`D ⊂ Ω` with smooth boundary, and a solution `u ∈ H₀¹(Ω)` (possibly slightly more
regular) of `-Δu = (u₊)^3` in `D` and `-Δu = (u₋)^3` in `Ω \ closure D`, one must
have `D = Ω₊ := {x ∈ Ω | u x > 0}`.

Earlier editions had mathematical gaps:
- `mo-376132` used the trivial zero function `u ≡ 0`, leaving `Ω₊ = ∅`.
- `mo-376132-c2` allowed `u₊` and `u₋` to be arbitrary nonnegative functions
  summing to `u` rather than fixing `u₊(x) = max (u x) 0`.

This edition fixes both issues:
- `posPart u x := max (u x) 0` encodes the genuine positive part `u₊`.
- Because the source mentions both `u = u₊ + u₋` and `u₊, u₋ ≥ 0` (noting that
  `u₋` is not quite the usual negative part), we record both standard conventions:
  `negPartNonneg u x := max (-u x) 0` and `negPartSigned u x := min (u x) 0`.
  Since the counterexample satisfies `u x > 0` everywhere on `Ω = (-1, 1)`, both
  conventions vanish identically on `Ω`, so `u₊ = u > 0`, `u₋ = 0`, and
  `u = u₊ + u₋` with `u₊, u₋ ≥ 0` all hold simultaneously.
- Regularity is `C^{1,1}(ℝ) ∩ H₀¹(Ω)` (global `C¹` with globally Lipschitz
  derivative, smooth on `D` and on `Ω \ closure D`, zero boundary values, and
  explicit `H¹`-approximation by `C_c^∞(Ω)` functions), which is sharp since
  `C²` regularity forces `u = 0` on `∂D ∩ Ω` by continuity of `Δu`.
- Both the pointwise equations on `D` and `Ω \ closure D` and the global weak
  formulation on `Ω` against all test functions in `C_c^∞(Ω)` are required.
-/

namespace OMA.S_mo_376132_c3

open scoped ContDiff

/-- Positive part of a real-valued function: `u₊(x) = max (u x) 0`. -/
def posPart (u : ℝ → ℝ) (x : ℝ) : ℝ := max (u x) 0

/-- Standard nonnegative negative part: `u₋(x) = max (-u x) 0`. -/
def negPartNonneg (u : ℝ → ℝ) (x : ℝ) : ℝ := max (-u x) 0

/-- Signed negative part satisfying `u = u₊ + u₋`: `u₋(x) = min (u x) 0`. -/
def negPartSigned (u : ℝ → ℝ) (x : ℝ) : ℝ := min (u x) 0

/-- Membership in `H₀¹(-1, 1)` for a `C¹` function: zero boundary values at `±1`
    and approximation in the `H¹(-1, 1)` norm by functions in `C_c^∞(-1, 1)`. -/
def InH01UnitInterval (u : ℝ → ℝ) : Prop :=
  u (-1) = 0 ∧ u 1 = 0 ∧
  ∀ ε : ℝ, 0 < ε → ∃ φ : ℝ → ℝ,
    ContDiff ℝ ∞ φ ∧
    tsupport φ ⊆ Set.Ioo (-1 : ℝ) 1 ∧
    (∫ x in Set.Ioo (-1 : ℝ) 1, (u x - φ x) ^ 2) < ε ∧
    (∫ x in Set.Ioo (-1 : ℝ) 1, (deriv u x - deriv φ x) ^ 2) < ε

theorem main :
    ∃ a : ℝ, a ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ u : ℝ → ℝ,
      let Ω : Set ℝ := Set.Ioo (-1 : ℝ) 1
      let D : Set ℝ := Set.Ioo (-a) a
      ContDiff ℝ 1 u ∧
      (∃ K : NNReal, LipschitzWith K (deriv u)) ∧
      ContDiffOn ℝ ∞ u D ∧
      ContDiffOn ℝ ∞ u (Ω \ closure D) ∧
      InH01UnitInterval u ∧
      (∀ x ∈ Ω, 0 < u x) ∧
      (∀ x ∈ D, -deriv (deriv u) x = (posPart u x) ^ 3) ∧
      (∀ x ∈ Ω \ closure D,
        -deriv (deriv u) x = (negPartNonneg u x) ^ 3 ∧
        -deriv (deriv u) x = (negPartSigned u x) ^ 3) ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ω →
        (∫ x in Ω, deriv u x * deriv ψ x) =
          (∫ x in D, (posPart u x) ^ 3 * ψ x) +
          (∫ x in Ω \ closure D, (negPartNonneg u x) ^ 3 * ψ x) ∧
        (∫ x in Ω, deriv u x * deriv ψ x) =
          (∫ x in D, (posPart u x) ^ 3 * ψ x) +
          (∫ x in Ω \ closure D, (negPartSigned u x) ^ 3 * ψ x)) ∧
      D ≠ {x ∈ Ω | 0 < u x} := by
  sorry

end OMA.S_mo_376132_c3
