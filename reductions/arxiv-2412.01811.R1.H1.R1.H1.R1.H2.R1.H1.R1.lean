import OMAReductions.R_arxiv_2412_01811_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! A finite set of determining evaluations gives an actual basis of local sections. -/

open Set OMA.S_arxiv_2412_01811
open scoped BigOperators ContDiff Manifold

namespace OMA.R_arxiv_2412_01811_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Coordinates n) X]
    (U : X → Set X) (D : Transition n X), IsTrivializingCover (n := n) U →
    (∃ T : Finset X, ∀ h, IsSection U D h → (∀ x ∈ T, atPoint h x = 0) →
        ∀ x, atPoint h x = 0) →
    (∃ h, IsSection U D h ∧ ∃ x, atPoint h x ≠ 0) →
    ∃ (k : ℕ) (a : Fin k → LocalSection n X), 0 < k ∧ IsSectionBasis U D a

def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [CompactSpace X] [ChartedSpace (Coordinates n) X]
    [IsManifold (ComplexModel n) ω X] (U : X → Set X) (L : Transition n X),
    IsTrivializingCover (n := n) U → IsLineBundleTransition U L →
    ∃ T : Finset X, ∀ h, IsSection U
      (fun b c z => canonicalTransition b c z * L b c z ^ (3 * n + 1)) h →
      (∀ x ∈ T, atPoint h x = 0) → ∀ x, atPoint h x = 0

def H3 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (ComplexModel n) ω X],
  ∀ (U : X → Set X) (L : Transition n X), IsTrivializingCover (n := n) U →
    IsLineBundleTransition U L →
    ∀ (m d : ℕ) (s : Fin d → LocalSection n X),
    0 < m → 0 < d → IsVeryAmpleSystem U L m s →
    ∃ h, IsSection U (fun b c z => canonicalTransition b c z * L b c z ^ (3 * n + 1)) h ∧
      ∃ x, atPoint h x ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2412_01811_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro extract finite nonvanish n hlo hhi _ _ X _ _ _ _ _ _ _ U L hU hL m d s hm hd hs
  exact extract n X U _ hU (finite n X U L hU hL)
    (nonvanish n hlo hhi X U L hU hL m d s hm hd hs)

end OMA.R_arxiv_2412_01811_R1_H1_R1_H1_R1_H2_R1_H1_R1
