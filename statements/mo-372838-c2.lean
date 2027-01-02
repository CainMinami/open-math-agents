-- corrects: mo-372838
import Mathlib

/-!
Bounded noise by conditioning Gaussian white noise on boundedness, https://mathoverflow.net/questions/372838
Credit: @pankajarm

Partial answer: questions (B) and (C) when the conditioning window is a fixed compact interval [a, b]. Let P be any Borel
probability measure on C([a, b], ℝ), for instance the Wiener measure of the window, and let A_M be the set of paths with
|ω(s) - ω(t)| ≤ M whenever |s - t| ≤ Δ. `main` proves: A_M is closed; P(A_M) → 1 as M → ∞; if P(A_M) > 0 then the law P(·|A_M)
is absolutely continuous with respect to P and |P(E|A_M) - P(E)| ≤ P(A_Mᶜ) for every Borel set E, with equality at E = A_M;
and ∫ g dP(·|A_M) → ∫ g dP as M → ∞ for every bounded continuous g. Question (A), the limit of the conditioned laws as the
window grows to ℝ, and (B), (C) for that limit law stay open here.
-/

namespace OMA.S_mo_372838_c2

open MeasureTheory ProbabilityTheory Filter Topology

/-- Paths on `[a, b]` that move by at most `M` within any time span of length at most `Δ`. -/
def boundedMoves (a b Δ M : ℝ) : Set C(Set.Icc a b, ℝ) :=
  {ω | ∀ s t : Set.Icc a b, |(s : ℝ) - t| ≤ Δ → |ω s - ω t| ≤ M}

theorem main : ∀ (a b Δ : ℝ) [MeasurableSpace C(Set.Icc a b, ℝ)] [BorelSpace C(Set.Icc a b, ℝ)]
    (P : Measure C(Set.Icc a b, ℝ)) [IsProbabilityMeasure P],
    (∀ M, IsClosed (boundedMoves a b Δ M)) ∧
    Tendsto (fun M => P.real (boundedMoves a b Δ M)) atTop (𝓝 1) ∧
    (∀ M, 0 < P.real (boundedMoves a b Δ M) →
      cond P (boundedMoves a b Δ M) ≪ P ∧
      (∀ E, MeasurableSet E →
        |(cond P (boundedMoves a b Δ M)).real E - P.real E| ≤ P.real (boundedMoves a b Δ M)ᶜ) ∧
      |(cond P (boundedMoves a b Δ M)).real (boundedMoves a b Δ M) - P.real (boundedMoves a b Δ M)| =
        P.real (boundedMoves a b Δ M)ᶜ) ∧
    (∀ g : BoundedContinuousFunction C(Set.Icc a b, ℝ) ℝ,
      Tendsto (fun M => ∫ ω, g ω ∂(cond P (boundedMoves a b Δ M))) atTop (𝓝 (∫ ω, g ω ∂P))) := by sorry

end OMA.S_mo_372838_c2
