-- corrects: arxiv-2011.04915
import Mathlib

/-!
Correlation Decay and the Absence of Zeros Property of Partition Functions, https://arxiv.org/abs/2011.04915 (David Gamarnik)

The paper shows that a zero-free partition function forces an asymptotic form of strong spatial mixing (SSM), at distances
ω(log n). Conjecture: "our main result below extends to the case of SSM as originally defined and thus to all graphs,
including expanders".

Partial answer: `main` is an explicit inequality for the hard-core (independent set) model on every finite graph G. Suppose
that the independence polynomials of all induced subgraphs of G have no complex zero of modulus < R, and let 0 < x < R. Fix a set T
of vertices and two boundary conditions A, A' ⊆ T which differ only at distance at least d from a vertex v ∉ T. Then the
conditional probabilities that v is occupied differ by at most 8 |V| (x/R)^d / (1 - x/R).
There is no degree, growth or amenability assumption. What is missing for the conjecture is the removal of the factor |V|: the bound
is useful only for d larger than a constant times log |V|, as in the paper. So SSM in the original sense is not proved,
and other models (colourings, matchings) are not treated. The result has the strength of the paper's theorem for
this model, with an explicit constant; the proof (agreement of Taylor coefficients up to order d, then a bound on power sums of
inverse roots) follows the idea of the paper.

Model: an independent set I has weight x^|I|; `occupied` is the conditional probability of v ∈ I given I ∩ T = A;
distance is the extended graph distance `G.edist`.

The parent stated only that inverse-root power sums are additive over disjoint unions of graphs.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2011_04915_c2

/-- `I` is an independent set of `G`. -/
def Indep {V : Type} (G : SimpleGraph V) (I : Finset V) : Prop := ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b

open Classical in
/-- The independence polynomial of the subgraph of `G` induced on `S`, evaluated at `x`. -/
noncomputable def Z {V : Type} [Fintype V] {K : Type} [CommRing K] (G : SimpleGraph V) (S : Finset V) (x : K) : K :=
  ∑ I ∈ S.powerset with Indep G I, x ^ I.card

open Classical in
/-- Hard-core probability, at fugacity `x`, that `v` is occupied given that the occupied set meets `T` exactly in `A`. -/
noncomputable def occupied {V : Type} [Fintype V] (G : SimpleGraph V) (x : ℝ) (T A : Finset V) (v : V) : ℝ :=
  (∑ I : Finset V with Indep G I ∧ I ∩ T = A ∧ v ∈ I, x ^ I.card) /
    ∑ I : Finset V with Indep G I ∧ I ∩ T = A, x ^ I.card

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (R x : ℝ), 0 < x → x < R →
    (∀ (S : Finset V) (z : ℂ), ‖z‖ < R → Z G S z ≠ 0) →
    ∀ (T A A' : Finset V) (v : V) (d : ℕ), v ∉ T → A ⊆ T → A' ⊆ T →
      Indep G A → Indep G A' →
      (∀ t ∈ T, ¬ (t ∈ A ↔ t ∈ A') → (d : ℕ∞) ≤ G.edist v t) →
      |occupied G x T A v - occupied G x T A' v|
        ≤ 8 * Fintype.card V * (x / R) ^ d / (1 - x / R) := by sorry

end OMA.S_arxiv_2011_04915_c2
