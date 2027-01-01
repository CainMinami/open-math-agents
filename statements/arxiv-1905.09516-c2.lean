-- corrects: arxiv-1905.09516
import Mathlib

/-!
Finiteness of topological entropy for locally compact abelian groups, https://arxiv.org/abs/1905.09516
(Dikran Dikranjan, Anna Giordano Bruno, Francesco G. Russo)
Question: does the Addition Theorem h(φ) = h(φ|H) + h(φ̄ on G/H) hold for every continuous endomorphism φ of a locally
compact abelian group G and every closed φ-invariant subgroup H? "Its validity in the general case remains an
open problem."

Partial answer: `main` proves, for Hausdorff locally compact abelian G, continuous φ and closed φ-invariant H:
(1) the Addition Theorem for (G, φ, H) holds if and only if it holds for (N, φ|N, H ∩ N), for any φ-invariant open
    subgroup N of G;
(2) it holds when H is open;
(3) it holds when H ∩ N is trivial for some φ-invariant open subgroup N.
The Addition Theorem for general closed H stays open.
(2) is Lemma 3.3 of the paper, and (1) is a version of its Proposition 3.6 for one triple, as an equivalence.

Topological entropy is computed from Haar measure: the supremum over compact neighbourhoods U of 1 of
limsup -log μ(U ∩ φ⁻¹U ∩ ... ∩ φ⁻ⁿU) / (n+1). Haar measures on G differ by a constant factor, which does not change the
limsup, so the supremum over Haar measures μ in the definition is the value for any one of them.
The parent stated only that this entropy can be computed from a base of compact neighbourhoods.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1905_09516_c2

open Filter MeasureTheory
open scoped Topology

/-- `U ∩ φ⁻¹U ∩ ... ∩ φ⁻ⁿU`. -/
def cotrajectory {G : Type} (φ : G → G) (U : Set G) (n : ℕ) : Set G :=
  ⋂ i ∈ Finset.range (n + 1), (φ^[i]) ⁻¹' U

/-- `limsup -log μ(U ∩ φ⁻¹U ∩ ... ∩ φ⁻ⁿU) / (n+1)`. -/
noncomputable def localEntropy {G : Type} [MeasurableSpace G] (μ : Measure G) (φ : G → G) (U : Set G) :
    EReal :=
  limsup (fun n : ℕ => ((-Real.log (μ.real (cotrajectory φ U n)) / (n + 1) : ℝ) : EReal)) atTop

/-- Topological entropy of an endomorphism of a locally compact group, by Haar measure. -/
noncomputable def topEntropy {G : Type} [Group G] [TopologicalSpace G] (φ : G →* G) : EReal :=
  letI : MeasurableSpace G := borel G
  ⨆ (μ : Measure G) (_ : μ.IsHaarMeasure) (U : Set G) (_ : IsCompact U ∧ U ∈ 𝓝 (1 : G)),
    localEntropy μ φ U

/-- The restriction of `φ` to an invariant subgroup. -/
def restr {G : Type} [CommGroup G] (φ : G →* G) (H : Subgroup G) (h : H ≤ H.comap φ) : H →* H :=
  (φ.comp H.subtype).codRestrict H (fun x => h x.2)

/-- The Addition Theorem for the triple `(G, φ, H)`. -/
def AT {G : Type} [CommGroup G] [TopologicalSpace G] (φ : G →* G) (H : Subgroup G)
    (h : H ≤ H.comap φ) : Prop :=
  topEntropy φ = topEntropy (restr φ H h) + topEntropy (QuotientGroup.map H H φ h)

theorem main : ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (φ : G →* G) (H : Subgroup G) (hH : H ≤ H.comap φ),
    Continuous φ → IsClosed (H : Set G) →
      (∀ (N : Subgroup G) (hN : N ≤ N.comap φ), IsOpen (N : Set G) →
        (AT φ H hH ↔ AT (restr φ N hN) (H.subgroupOf N) (fun x hx => hH hx))) ∧
      (IsOpen (H : Set G) → AT φ H hH) ∧
      ((∃ N : Subgroup G, N ≤ N.comap φ ∧ IsOpen (N : Set G) ∧ H ⊓ N = ⊥) → AT φ H hH) := by sorry

end OMA.S_arxiv_1905_09516_c2
