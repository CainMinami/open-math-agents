-- corrects: mo-195117-c2
import Mathlib

/-!
# The level set of convolution

Source: https://mathoverflow.net/questions/195117

The source considers an ellipsoid
`Ω = {(x, y, z) ∈ ℝ³ | a x² + b y² + c z² < 1}` (`a, b, c > 0`) and a function
`u(x, y, z) = f(a x² + b y² + c z²)` in `C²(Ω̄) ∩ C∞(Ω)` vanishing on `∂Ω` and
extended by `0` outside `Ω`, together with its Newtonian potential
`V u x = ∫ y, u y / |x - y|`. It asks two questions:
1. Are the superlevel sets `{x | t < V u x}` convex?
2. How do the superlevel sets of `V u` depend on the profile `f`?

What was missing in `mo-195117-c2`: `mo-195117-c2` only gave a spheroid
counterexample disproving convexity (Question 1) and omitted Question 2.

This edition (`mo-195117-c3`) answers both questions in full generality:
- Part 1 establishes the exact ellipsoidal potential formula in terms of `f`
  for every `a, b, c > 0` and every profile `f` continuous on `[0, ∞)` vanishing
  on `[1, ∞)`:
  `V (f ∘ Q a b c) x = π * ∫ τ in Ioi 0, tailInt f (Qtau a b c τ x) * ellipWeight a b c τ`,
  where `Qtau a b c τ x = a*x₁²/(1+a*τ) + b*x₂²/(1+b*τ) + c*x₃²/(1+c*τ)` and
  `tailInt f s = ∫ m in min s 1..1, f m`.
- Part 2 establishes monotonicity of the superlevel sets in `tailInt f`.
- Part 3 establishes the exact global maximum at `0` and nonemptiness threshold
  in terms of `∫₀¹ f`, coordinate-box monotonicity (hence reflection symmetry
  and star-shapedness about `0`), convexity of all superlevel sets in the
  spherical case `a = b = c`, and strict anisotropy / non-ellipsoidality in
  every non-spherical case `a < c`.
- Part 4 disproves convexity of both open and closed superlevel sets in general
  for a `C∞(ℝ³)` profile `u = f ∘ Q a b c` with `f` nonnegative and strictly
  decreasing on `[0, 1]` and `u x > 0 ↔ Q a b c x < 1`. The counterexample
  construction adapts the two-scale prolate-spheroid construction from
  `mo-195117-c2`.
-/

namespace OMA.S_mo_195117_c3

open MeasureTheory Set

abbrev E := ℝ × ℝ × ℝ

def Q (a b c : ℝ) (x : E) : ℝ :=
  a * x.1 ^ 2 + b * x.2.1 ^ 2 + c * x.2.2 ^ 2

noncomputable def Qtau (a b c τ : ℝ) (x : E) : ℝ :=
  a * x.1 ^ 2 / (1 + a * τ) + b * x.2.1 ^ 2 / (1 + b * τ) + c * x.2.2 ^ 2 / (1 + c * τ)

def D (x y : E) : ℝ :=
  (x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2

noncomputable def V (u : E → ℝ) (x : E) : ℝ :=
  ∫ y, u y / Real.sqrt (D x y)

noncomputable def tailInt (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ m in min s 1..1, f m

noncomputable def ellipWeight (a b c τ : ℝ) : ℝ :=
  (Real.sqrt ((1 + a * τ) * (1 + b * τ) * (1 + c * τ)))⁻¹

def ValidProfile (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ ∀ s, 1 ≤ s → f s = 0

def SmoothStrictlyDecreasing (a b c : ℝ) (f : ℝ → ℝ) (u : E → ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧
  ValidProfile f ∧
  0 < f 0 ∧ (∀ s, 0 ≤ f s) ∧ Antitone f ∧
  (∀ s t, 0 ≤ s → s < t → t ≤ 1 → f t < f s) ∧
  u = f ∘ Q a b c ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) u ∧ HasCompactSupport u ∧
  (∀ x, 0 < u x ↔ Q a b c x < 1)

theorem main :
    (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      ∀ f : ℝ → ℝ, ValidProfile f →
        ∀ x : E,
          V (f ∘ Q a b c) x =
            Real.pi * ∫ τ in Ioi (0 : ℝ),
              tailInt f (Qtau a b c τ x) * ellipWeight a b c τ) ∧
    (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      ∀ f₁ f₂ : ℝ → ℝ, ValidProfile f₁ → ValidProfile f₂ →
        (∀ s ∈ Icc (0 : ℝ) 1, tailInt f₁ s ≤ tailInt f₂ s) →
          ∀ t : ℝ, {x : E | t < V (f₁ ∘ Q a b c) x} ⊆ {x : E | t < V (f₂ ∘ Q a b c) x}) ∧
    (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      ∀ f : ℝ → ℝ, ValidProfile f → (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f s) → 0 < f 0 →
        let u := f ∘ Q a b c
        let vmax := Real.pi * (∫ τ in Ioi (0 : ℝ), ellipWeight a b c τ) * ∫ m in (0 : ℝ)..1, f m
        V u 0 = vmax ∧
        (∀ x : E, x ≠ 0 → V u x < vmax) ∧
        (∀ t : ℝ, ({x : E | t < V u x}).Nonempty ↔ t < vmax) ∧
        (∀ x y : E, |x.1| ≤ |y.1| → |x.2.1| ≤ |y.2.1| → |x.2.2| ≤ |y.2.2| →
          V u y ≤ V u x) ∧
        (a = b → b = c → ∀ t : ℝ, Convex ℝ {x : E | t < V u x}) ∧
        (a < c → ∀ r : ℝ, 0 < r →
          V u (0, 0, r) < V u (r, 0, 0) ∧
          V u (r / Real.sqrt a, 0, 0) < V u (0, 0, r / Real.sqrt c))) ∧
    (∃ a b c f u, SmoothStrictlyDecreasing a b c f u ∧
      ∃ t : ℝ, 0 < t ∧
        ¬ Convex ℝ {x : E | t < V u x} ∧
        ¬ Convex ℝ {x : E | t ≤ V u x}) := by sorry

end OMA.S_mo_195117_c3
