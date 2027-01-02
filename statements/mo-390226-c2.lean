-- corrects: mo-390226
import Mathlib

/-!
Dustin G. Mixon, When does A-A avoid A?
https://mathoverflow.net/questions/390226 (CC BY-SA)

At each cutoff we use the continuous density on the open interval of
possible differences. The CDF is continuous even at the two endpoints,
excluding boundary atoms. No matching of derivatives across a cutoff is
required. Convergence of strict cumulative probabilities at every threshold
is equivalent to weak convergence for a continuous limiting CDF.

The criterion tests only local bins of pair differences. For each fixed
bin, the required observation horizon may depend on both ends of the bin.
No convergence of the frequency of any fixed bin is assumed.
-/

namespace OMA.S_mo_390226_c2
open Set Filter Topology

def pairs (A : Set ℝ) (s t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.2 < t ∧ p.2 - p.1 < s}

def Samplable (A : Set ℝ) : Prop :=
  ∀ s > 0, ∀ᶠ t in (atTop : Filter ℝ), (pairs A s t).Finite ∧ (pairs A s t).Nonempty

noncomputable def empirical (A : Set ℝ) (s t x : ℝ) : ℝ :=
  ((pairs A (min x s) t).ncard : ℝ) / (pairs A s t).ncard

def LimitLaw (A : Set ℝ) (s : ℝ) : Prop :=
  ∃ F d : ℝ → ℝ, Continuous F ∧ Monotone F ∧
    (∀ x ≤ 0, F x = 0) ∧ (∀ x ≥ s, F x = 1) ∧
    (∀ x, Tendsto (fun t => empirical A s t x) atTop (𝓝 (F x))) ∧
    ContinuousOn d (Ioo 0 s) ∧
    ∀ x ∈ Ioo 0 s, HasDerivAt F (d x) x ∧ 0 ≤ d x ∧ (x ∈ A → d x = 0)

/-- Near either endpoint the intervening bin has arbitrarily small mass. -/
def EdgeControl (P : ℝ → ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ x ∈ ({0, s} : Set ℝ), ∀ ε : ℝ, 0 < ε →
    ∀ᶠ y in 𝓝 x, ∀ᶠ t in atTop, dist (P t y) (P t x) < ε

/-- At x, nearby anchors u and sufficiently short bins from u to v
have frequency per unit length close to r. Reversing a bin changes
the signs of both numerator and denominator. -/
def BinTest (P : ℝ → ℝ → ℝ) (x r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝 x, ∀ᶠ v in 𝓝[≠] u, ∀ᶠ t in atTop,
    dist ((P t v - P t u) / (v - u)) r < ε

theorem main :
    ∀ (A : Set ℝ) (_ : A ⊆ Ioi 0) (_ : DiscreteTopology A),
      (Samplable A ∧ ∀ s > 0, LimitLaw A s) ↔
      (Samplable A ∧ ∀ s > 0, EdgeControl (empirical A s) s ∧
        ∀ x ∈ Ioo 0 s, ∃ r : ℝ, (x ∈ A → r = 0) ∧ BinTest (empirical A s) x r) := by
  sorry

end OMA.S_mo_390226_c2
