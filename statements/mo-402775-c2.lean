-- corrects: mo-402775
import Mathlib

/-!
MathOverflow 402775. A sufficient condition and an isometric obstruction.

A block is a set whose translates are equal or disjoint. Examples include
fibres of equivariant maps and loci with a prescribed point stabilizer.
We allow a single connected component of a block. Minimality is tested
against *all* covering subgroups, without any closedness restriction.

The compatible extended metric need not be preserved in the first two parts.
The last part applies in particular to the Riemannian extended distance.
-/

namespace OMA.S_mo_402775_c2

open scoped ContDiff Manifold

variable {G M : Type} [Group G] [MulAction G M]

def preserves (S : Set M) (H : Subgroup G) : Prop :=
  ∀ g ∈ H, ∀ x ∈ S, g • x ∈ S

def covers (S : Set M) (H : Subgroup G) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ g ∈ H, g • x = y

def hasPair (G : Type) [Group G] [MulAction G M] (S : Set M) : Prop :=
  ∃ L U : Subgroup G, L ≤ U ∧ covers S L ∧
    (∀ K : Subgroup G, K ≤ L → covers S K → L ≤ K) ∧
    preserves S U ∧ (∀ K : Subgroup G, preserves S K → K ≤ U)

def block (G : Type) [Group G] [MulAction G M] (B : Set M) : Prop :=
  ∀ g : G, ∀ x ∈ B, g • x ∈ B → ∀ z ∈ B, g • z ∈ B

theorem main :
    ∀ (E F D : Type)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
      (G M : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
      [EMetricSpace M] [SecondCountableTopology M] [ChartedSpace F M]
      [IsManifold 𝓘(ℝ, F) ∞ M] [MulAction G M]
      [ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G M] [MulAction.IsPretransitive G M]
      (S : Set M) [ChartedSpace D S] [IsManifold 𝓘(ℝ, D) ∞ S],
      Manifold.IsSmoothEmbedding 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ (Subtype.val : S → M) →
      ∀ a ∈ S,
      (({g : G | g • a = a}).Finite →
        (hasPair G S ↔ ∃ H : Subgroup G, preserves S H ∧ covers S H) ∧
        (∀ B : Set M, block G B → S = connectedComponentIn B a → hasPair G S)) ∧
      ((∀ g : G, Isometry (fun x : M => g • x)) →
        (∃ H : Subgroup G, preserves S H ∧ covers S H) → IsClosed S) := by sorry

end OMA.S_mo_402775_c2
