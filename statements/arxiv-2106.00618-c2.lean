-- corrects: arxiv-2106.00618
import Mathlib

/-!
Large strongly anti-Urysohn spaces exist, https://arxiv.org/abs/2106.00618
István Juhász, Saharon Shelah, Lajos Soukup, Zoltán Szentmiklóssy

Question: "It remains open if SAU spaces of cardinality > 2^𝔠 could exist", where a Hausdorff space is
strongly anti-Urysohn (SAU) if it has at least two non-isolated points and any two infinite closed
subsets of it intersect.

Partial answer: `main` proves the bound `2^𝔠` for every SAU space in which each point has a neighbourhood
of cardinality at most `2^𝔠` (in particular for every locally countable one, the class in which the paper
builds its example of size `2^𝔠`), and for every separable SAU space. The locally countable case is stated and
proved in the paper, and the same short argument gives the first bound; the separable case holds for every
Hausdorff space (classical). It also says where the obstruction sits
in a hypothetical larger example: if an SAU space `X` has cardinality `> 2^𝔠`, then the closure of every
infinite subset of `X` contains a point all of whose neighbourhoods have cardinality `> 2^𝔠`.
Whether an SAU space of cardinality `> 2^𝔠` exists stays open.

The parent stated a fact on countable discrete sets of free ultrafilters, which is not about the size of
SAU spaces. We did not check whether the version with neighbourhoods of size `2^𝔠` is in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2106_00618_c2

open Cardinal Topology

/-- Strongly anti-Urysohn: Hausdorff, at least two non-isolated points, and any two infinite closed
subsets intersect. -/
def SAU (X : Type) [TopologicalSpace X] : Prop :=
  T2Space X ∧ (∃ x y : X, x ≠ y ∧ ¬ IsOpen ({x} : Set X) ∧ ¬ IsOpen ({y} : Set X)) ∧
    ∀ A B : Set X, IsClosed A → IsClosed B → A.Infinite → B.Infinite → (A ∩ B).Nonempty

theorem main : ∀ (X : Type) [TopologicalSpace X], SAU X →
    ((∀ x : X, ∃ U ∈ 𝓝 x, #U ≤ 2 ^ 𝔠) → #X ≤ 2 ^ 𝔠) ∧
    ((∀ x : X, ∃ U ∈ 𝓝 x, U.Countable) → #X ≤ 2 ^ 𝔠) ∧
    (TopologicalSpace.SeparableSpace X → #X ≤ 2 ^ 𝔠) ∧
    (2 ^ 𝔠 < #X → ∀ D : Set X, D.Infinite → ∃ x ∈ closure D, ∀ U ∈ 𝓝 x, 2 ^ 𝔠 < #U) := by sorry

end OMA.S_arxiv_2106_00618_c2
