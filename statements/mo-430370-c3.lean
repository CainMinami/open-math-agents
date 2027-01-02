-- corrects: mo-430370-c2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Problem `mo-430370-c3`: Anisotropic Calderón–Zygmund decomposition with exact `(r, r^p)` cylinders

Source: https://mathoverflow.net/questions/430370

## What was missing in prior editions
- `mo-430370` relaxed the exact `(r, r^p)` cylinder scaling to approximate anisotropic dyadic
  cylinders satisfying `r^p ≤ h ≤ 2 r^p`, each merely contained in an exact cylinder of comparable
  volume.
- `mo-430370-c2` proved only a geometric subdivision lemma for half-open boxes when
  `p = log h / log k` (`k, h ≥ 2` integers), omitting `f ∈ L^1`, the threshold `α > 0`, the
  good/bad functions `g` and `b_i`, cancellation, `L^1`/`L^∞` estimates, measure bounds, and all
  exponents `p > 0` not of the form `log h / log k`.

## Corrected statement
For every spatial dimension `d ≥ 1` and every real exponent `p ∈ (0, ∞)` (rational or irrational),
there exist constants `C > 0` and `N : ℕ` (depending only on `d` and `p`, independent of `f` and
`α`) such that for every threshold `α > 0` and every `f ∈ L^1(ℝ^d × ℝ)`, there is a countable
family of exact translated cylinders `Q_i = (x_i - r_i, x_i + r_i)^d × (t_i - r_i^p / 2, t_i + r_i^p / 2)`
of spatial radius `r_i > 0` and time height `r_i^p`, together with functions `g` and `b_i`, such
that:
1. The cylinders `Q_i` have bounded overlap: every point lies in at most `N` of them.
2. `f = g + ∑' i, b_i` pointwise everywhere.
3. `g ∈ L^1`, `|g| ≤ C α` almost everywhere, and `‖g‖₁ ≤ C ‖f‖₁`.
4. Each `b_i` is integrable, supported in `Q_i`, has `∫ b_i = 0`, and satisfies
   `‖b_i‖₁ ≤ C α |Q_i|`, with `∑' i, ‖b_i‖₁ ≤ C ‖f‖₁`.
5. `∑' i, |Q_i| ≤ (C / α) ‖f‖₁` (with summability explicitly asserted).
-/

open MeasureTheory Set

namespace OMA.S_mo_430370_c3

/-- Space-time `ℝ^d × ℝ` equipped with product Lebesgue measure. -/
abbrev SpaceTime (d : ℕ) : Type := (Fin d → ℝ) × ℝ

/-- Parameters `(x₀, t₀, r)` for an exact anisotropic cylinder `Q_{r, r^p}` with `r > 0`. -/
structure ExactCylinder (d : ℕ) where
  x0 : Fin d → ℝ
  t0 : ℝ
  r : ℝ
  r_pos : 0 < r

/-- The open exact cylinder `(x₀ - r, x₀ + r)^d × (t₀ - r^p / 2, t₀ + r^p / 2)` in `ℝ^d × ℝ`,
whose base is a cube of radius `r` in `ℝ^d` and whose height in the time direction is `r^p`. -/
def ExactCylinder.toSet {d : ℕ} (p : ℝ) (Q : ExactCylinder d) : Set (SpaceTime d) :=
  (Set.pi Set.univ (fun j : Fin d => Ioo (Q.x0 j - Q.r) (Q.x0 j + Q.r))) ×ˢ
    Ioo (Q.t0 - Q.r ^ p / 2) (Q.t0 + Q.r ^ p / 2)

/-- Full anisotropic Calderón–Zygmund decomposition on `ℝ^d × ℝ` with exact `(r, r^p)` cylinders
and bounded overlap, for every `d ≥ 1` and every `p > 0`. -/
theorem main :
    ∀ (d : ℕ) (p : ℝ), 0 < d → 0 < p →
      ∃ (C : ℝ) (N : ℕ), 0 < C ∧
        ∀ (α : ℝ), 0 < α →
          ∀ (f : SpaceTime d → ℝ), Integrable f volume →
            ∃ (ι : Type) (_ : Countable ι) (Q : ι → ExactCylinder d)
              (g : SpaceTime d → ℝ) (b : ι → SpaceTime d → ℝ),
              -- 1. Bounded overlap of exact `(r, r^p)` cylinders
              (∀ z : SpaceTime d, ∃ s : Finset ι,
                (∀ i : ι, z ∈ (Q i).toSet p → i ∈ s) ∧ s.card ≤ N) ∧
              -- 2. Pointwise decomposition `f = g + ∑' i, b i`
              (∀ z : SpaceTime d, f z = g z + ∑' i, b i z) ∧
              -- 3. Good function bounds (`L^∞` a.e. and `L^1`)
              Integrable g volume ∧
              (∀ᵐ z ∂volume, |g z| ≤ C * α) ∧
              (∫ z, |g z| ≤ C * ∫ z, |f z|) ∧
              -- 4. Bad function support, integrability, zero mean, and `L^1` bounds
              (∀ i, Function.support (b i) ⊆ (Q i).toSet p) ∧
              (∀ i, Integrable (b i) volume) ∧
              (∀ i, ∫ z, b i z = 0) ∧
              (∀ i, ∫ z, |b i z| ≤ C * α * volume.real ((Q i).toSet p)) ∧
              (Summable (fun i => ∫ z, |b i z|) ∧
                ∑' i, ∫ z, |b i z| ≤ C * ∫ z, |f z|) ∧
              -- 5. Measure sum bound on exact cylinders
              (Summable (fun i => volume.real ((Q i).toSet p)) ∧
                ∑' i, volume.real ((Q i).toSet p) ≤ (C / α) * ∫ z, |f z|) := by
  sorry

end OMA.S_mo_430370_c3
