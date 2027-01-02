-- corrects: arxiv-2501.12805
import Mathlib

/-!
# Fractal local smoothing for the half-wave propagator

Source: https://arxiv.org/abs/2501.12805 (version 1; David Beltran, Joris Roos, Alex Rutar and
Andreas Seeger, "A fractal local smoothing problem for the wave equation"), Introduction,
Conjecture 1.6: "Let E ⊂ [1, 2] and 1 < p ≤ q < ∞, q > p'. Then for every s > s_E(p, q) := (d + 1)/2
(1/p - 1/q) + (1/q) ν_E^♯(q (d - 1)/2 (1 - 1/p - 1/q)), there exists a constant C_{s,p,q} > 0 such
that" (∑_{t ∈ E_j} ‖exp(i t √(-Δ)) P_j f‖_q^q)^(1/q) ≤ C_{s,p,q} 2^(j s) ‖f‖_p "holds for all j ≥ 1
and all 2^(-j)-discretizations E_j of E."

**What was wrong.** The cut-off φ was asked to be `ContDiff ℝ ⊤`. In the current Mathlib this means
real analytic. An analytic φ with support in (1/4, 4) is 0, so the operator was 0 and the estimate
was empty.

**What changed.** φ is smooth, as in the source ("a smooth bump function supported in the interval
(1/4, 4)"). Nothing else changed in the conjecture.

Notes.
* P_j = φ(2^(-j) |D|). The estimate is stated for Schwartz functions f, on which the source defines
  the propagator. For finite p they are dense in L^p.
* ν_E^♯ is the Legendre-Assouad function (1.4) of the source, and N(S, δ) is the least number of
  intervals of length δ that cover S.
* A 2^(-j)-discretization of E is a maximal 2^(-j)-separated subset. It is finite because E is
  bounded.
* The constant may depend on d, φ, E, p, q and s, but not on j, on the discretization or on f.
* The source proves the case p = 2, and the case p = q for radial functions.
-/

namespace OMA.S_arxiv_2501_12805_c2

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

/-- The Euclidean space. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The least number of intervals of length delta covering S. -/
noncomputable def coveringNumber (S : Set ℝ) (δ : ℝ) : ℕ :=
  sInf {m : ℕ | ∃ a : Fin m → ℝ, S ⊆ ⋃ i, Set.Icc (a i) (a i + δ)}

/-- The Legendre-Assouad function, (1.4) of the source. -/
noncomputable def legendreAssouad (E : Set ℝ) (α : ℝ) : ℝ :=
  Filter.limsup (fun δ : ℝ =>
    let weightedCover := sSup {v : ℝ | ∃ a l : ℝ, δ ≤ l ∧ l ≤ 1 ∧
      v = l ^ (-α) * (coveringNumber (E ∩ Set.Icc a (a + l)) δ : ℝ)}
    Real.log weightedCover / Real.log (1 / δ)) (𝓝[>] (0 : ℝ))

/-- The critical exponent s_E(p, q). -/
noncomputable def criticalExponent (d : ℕ) (E : Set ℝ) (p q : ℝ) : ℝ :=
  ((d : ℝ) + 1) / 2 * (1 / p - 1 / q) +
    legendreAssouad E (q * ((d : ℝ) - 1) / 2 * (1 - 1 / p - 1 / q)) / q

/-- F is a maximal δ-separated subset of E. -/
def IsDiscretization (E : Set ℝ) (δ : ℝ) (F : Finset ℝ) : Prop :=
  (F : Set ℝ) ⊆ E ∧
    (F : Set ℝ).Pairwise (fun x y => δ ≤ |x - y|) ∧
    ∀ x ∈ E, x ∉ F → ∃ y ∈ F, |x - y| < δ

/-- The Fourier transform with the normalization of the source. -/
noncomputable def angularFourier {d : ℕ} (f : Space d → ℂ) (ξ : Space d) : ℂ :=
  ∫ y : Space d, Complex.exp (-(inner ℝ y ξ : ℂ) * Complex.I) * f y

/-- The multiplier of the half-wave operator times the annular frequency cutoff. -/
noncomputable def localizedHalfWave {d : ℕ} (φ : ℝ → ℝ) (j : ℕ) (t : ℝ)
    (f : Space d → ℂ) (x : Space d) : ℂ :=
  ((2 * (Real.pi : ℂ)) ^ d)⁻¹ *
    ∫ ξ : Space d,
      Complex.exp ((↑(inner ℝ x ξ + t * ‖ξ‖) : ℂ) * Complex.I) *
        (φ (‖ξ‖ / (2 : ℝ) ^ j) : ℂ) * angularFourier f ξ

/-- The conjectured fractal local smoothing estimate. -/
theorem main : ∀ (d : ℕ), 1 ≤ d → ∀ (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo (1 / 4 : ℝ) 4 →
    ∀ (E : Set ℝ), E ⊆ Set.Icc 1 2 →
    ∀ (p q s : ℝ), 1 < p → p ≤ q → p / (p - 1) < q →
      criticalExponent d E p q < s →
      ∃ C : ℝ, 0 < C ∧
        ∀ (j : ℕ), 1 ≤ j → ∀ F : Finset ℝ, IsDiscretization E ((2 : ℝ) ^ j)⁻¹ F →
          ∀ f : SchwartzMap (Space d) ℂ,
            ENNReal.rpow
              (∑ t ∈ F, ENNReal.rpow
                (eLpNorm (localizedHalfWave φ j t f) (ENNReal.ofReal q) volume) q)
              (1 / q) ≤
              ENNReal.ofReal (C * (2 : ℝ) ^ ((j : ℝ) * s)) *
                eLpNorm f (ENNReal.ofReal p) volume := by
  sorry

end OMA.S_arxiv_2501_12805_c2
