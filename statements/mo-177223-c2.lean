-- corrects: mo-177223
import Mathlib

/-!
MathOverflow 177223, Fred Dashiell. We use the weak dual model and the
open-set variation formula of the parent statement (Aryan-Poonacha).
By Riesz representation the dual norm is total variation on K. On K ∖ F
it is the supremum of absolute integrals against continuous unit tests
supported there, by regularity (approximate a finite partition by disjoint
compact pieces and extend their phases by disjoint Urysohn cutoffs).

We specify level two by the countable unions of locally closed sets
(Selivanov’s Borel hierarchy, see M. de Brecht, Quasi-Polish Spaces,
§3, https://arxiv.org/abs/1108.1445). The complement
need not be in this level, so in particular B need not be Gδ. Even the
ordinary Fσ bound can fail without metrizability.
-/

namespace OMA.S_mo_177223_c2

open Set

abbrev Ball (K 𝕜 : Type) [TopologicalSpace K] [CompactSpace K] [RCLike 𝕜] :=
  {L : WeakDual 𝕜 C(K, 𝕜) // ‖L.toStrongDual‖ ≤ 1}

noncomputable def B {K : Type} [TopologicalSpace K] [CompactSpace K]
    (𝕜 : Type) [RCLike 𝕜] (F : Set K) (ε : ℝ) : Set (Ball K 𝕜) :=
  {L | ‖L.val.toStrongDual‖ -
    (⨆ g : {g : C(K, 𝕜) // ‖g‖ ≤ 1 ∧ tsupport g ⊆ Fᶜ}, ‖L.val g.val‖) < ε}

def SigmaTwo {X : Type} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ C U : ℚ → Set X, (∀ q, IsClosed (C q)) ∧ (∀ q, IsOpen (U q)) ∧
    s = ⋃ q, C q ∩ U q

theorem main :
    (∀ (K 𝕜 : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] [RCLike 𝕜]
      (F : Set K), IsCompact F → ∀ ε : ℝ, 0 < ε →
      SigmaTwo (B 𝕜 F ε) ∧ @MeasurableSet (Ball K 𝕜) (borel _) (B 𝕜 F ε)) ∧
    (∃ (K : Type) (t : TopologicalSpace K) (c : CompactSpace K) (h : T2Space K)
      (F : Set K), IsCompact F ∧ ¬ SigmaTwo (B ℝ F 1)ᶜ) ∧
    (∃ (K : Type) (t : TopologicalSpace K) (c : CompactSpace K) (h : T2Space K)
      (F : Set K), IsCompact F ∧
      ¬ ∃ C : ℕ → Set (Ball K ℝ), (∀ n, IsClosed (C n)) ∧ B ℝ F 1 = ⋃ n, C n) := by
  sorry

end OMA.S_mo_177223_c2
