-- corrects: mo-439386
import Mathlib

/-!
Centralizer of each element of a subgroup contained in the normalizer of the subgroup,
https://mathoverflow.net/questions/439386
Credit: @pankajarm
This proves the observation the question starts from: if a finite group G acts faithfully on Ω and
is IBIS with every irredundant base of size 3, and (α, β) is irredundant (α is moved by G and β by
G_α), then C_G(x) ≤ N_G(G_α ∩ G_β) for every x ≠ 1 in G_α ∩ G_β. A list is irredundant when each
point is moved by the pointwise stabilizer of the points before it, and a base when its pointwise
stabilizer is trivial. The classification of all pairs (G, H) asked for is not covered.
-/

namespace OMA.S_mo_439386_c2

/-- Pointwise stabilizer of the points of a list. -/
def stab (G : Type) {Ω : Type} [Group G] [MulAction G Ω] (l : List Ω) : Subgroup G :=
  ⨅ a ∈ l, MulAction.stabilizer G a

/-- Every point of the list is moved by the pointwise stabilizer of its predecessors. -/
def IsIrredundant (G : Type) {Ω : Type} [Group G] [MulAction G Ω] (l : List Ω) : Prop :=
  ∀ i (h : i < l.length), ∃ g ∈ stab G (l.take i), g • l[i] ≠ l[i]

/-- The pointwise stabilizer of the list is trivial. -/
def IsBase (G : Type) {Ω : Type} [Group G] [MulAction G Ω] (l : List Ω) : Prop :=
  stab G l = ⊥

theorem main : ∀ (G Ω : Type) [Group G] [Finite G] [MulAction G Ω] [FaithfulSMul G Ω],
    (∀ l : List Ω, IsIrredundant G l → IsBase G l → l.length = 3) →
    ∀ α β : Ω, IsIrredundant G [α, β] →
    ∀ x ∈ MulAction.stabilizer G α ⊓ MulAction.stabilizer G β, x ≠ 1 →
      Subgroup.centralizer {x} ≤
        Subgroup.normalizer ((MulAction.stabilizer G α ⊓ MulAction.stabilizer G β : Subgroup G) :
          Set G) := by sorry

end OMA.S_mo_439386_c2
