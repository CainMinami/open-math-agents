-- corrects: arxiv-2409.00645
import Mathlib

/-!
On isomorphisms of m-Cayley digraphs, https://arxiv.org/abs/2409.00645
(Xing Zhang, Yuan-Quan Feng, Fu-Gang Yin, Jin-Xin Zhou)
Question: "1DCI-groups are just DCI-groups, and the classification of finite DCI-groups is a long-standing open problem".
A finite group `G` is a DCI-group if any two isomorphic Cayley digraphs `Cay(G, S)`, `Cay(G, T)` are related by an
automorphism of `G` carrying `S` to `T`.
Partial answer: necessary conditions for the classification. If `G` is a finite DCI-group, then
1. every subgroup of `G` is a DCI-group;
2. `G` has no element of order `p²` for an odd prime `p`;
3. `G` has no element of order 8.
So for odd `p` the Sylow `p`-subgroups of a DCI-group have exponent dividing `p`, and the exponent of a Sylow 2-subgroup
divides 4. Still open, and not settled here: which of the remaining groups are DCI-groups.
These conditions are known in the literature on CI-groups (Babai and Frankl, and others); the proof here is self-contained.
Modelling: `S` is a set with `1 ∉ S`; `x → y` is an arc of `Cay(G, S)` iff `x⁻¹ y ∈ S` (replacing `S` by `S⁻¹` turns this
into the convention `y x⁻¹ ∈ S`, with the same DCI-groups).
The parent stated Theorem 3.1 of the paper (a normalizer) instead of this problem.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2409_00645_c2

/-- `x → y` is an arc of the Cayley digraph `Cay(G, S)`. -/
def Arc {G : Type} [Group G] (S : Set G) (x y : G) : Prop := x⁻¹ * y ∈ S

/-- The Cayley digraphs `Cay(G, S)` and `Cay(G, T)` are isomorphic. -/
def CayIso {G : Type} [Group G] (S T : Set G) : Prop :=
  ∃ f : G ≃ G, ∀ x y, Arc S x y ↔ Arc T (f x) (f y)

/-- `G` is a DCI-group: isomorphic Cayley digraphs of `G` are related by an automorphism of `G`. -/
def IsDCI (G : Type) [Group G] : Prop :=
  ∀ S T : Set G, 1 ∉ S → 1 ∉ T → CayIso S T → ∃ σ : G ≃* G, σ '' S = T

theorem main :
    ∀ (G : Type) [Group G] [Finite G], IsDCI G →
      (∀ H : Subgroup G, IsDCI H) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ g : G, orderOf g ≠ p ^ 2) ∧
      (∀ g : G, orderOf g ≠ 8) := by sorry

end OMA.S_arxiv_2409_00645_c2
