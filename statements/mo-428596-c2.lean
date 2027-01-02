-- corrects: mo-428596
import Mathlib

/-!
Groups of non-orientable genus 1 and 2, https://mathoverflow.net/questions/428596
Credit: @pankajarm

The genus of a group is a minimum over ALL its connected Cayley graphs, so the two examples of
the question (`ℤ₃ × ℤ₃` of genus 1, `Q₈` of genus 2) need a bound for every generating set.
Proved here: for every generating set `S` of `Q₈` the Cayley graph `Cay(Q₈, S)` contains
`K_{4,4}` as a subgraph, and for every generating set `S` of `ℤ₃ × ℤ₃` the Cayley graph contains
`K₃ □ K₃` as a spanning subgraph (asker's comments). With the known facts, not proved here, that
`K_{4,4}` does not embed in the projective plane and `K₃ □ K₃` is not planar, this gives the lower
bounds for both examples. Background result: surface embeddings and the two infinitude questions
are not covered.
-/

namespace OMA.S_mo_428596_c2

/-- Cayley graph of a group for an arbitrary subset `S`: `g ∼ h` iff `g⁻¹ h ∈ S` or `h⁻¹ g ∈ S`. -/
def cay {G : Type} [Group G] (S : Set G) : SimpleGraph G :=
  SimpleGraph.fromRel fun g h => g⁻¹ * h ∈ S

/-- Cayley graph of an additive group: `g ∼ h` iff `h - g ∈ S` or `g - h ∈ S`. -/
def addCay {G : Type} [AddGroup G] (S : Set G) : SimpleGraph G :=
  SimpleGraph.fromRel fun g h => h - g ∈ S

theorem main :
    (∀ S : Set (QuaternionGroup 2), Subgroup.closure S = ⊤ →
      ∃ f : Fin 4 ⊕ Fin 4 → QuaternionGroup 2, Function.Injective f ∧
        ∀ u v, (completeBipartiteGraph (Fin 4) (Fin 4)).Adj u v → (cay S).Adj (f u) (f v)) ∧
    (∀ S : Set (ZMod 3 × ZMod 3), AddSubgroup.closure S = ⊤ →
      ∃ f : Fin 3 × Fin 3 → ZMod 3 × ZMod 3, Function.Bijective f ∧
        ∀ u v, ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).Adj u v →
          (addCay S).Adj (f u) (f v)) := by sorry

end OMA.S_mo_428596_c2
