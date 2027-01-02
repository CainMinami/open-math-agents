-- corrects: mo-460020
import Mathlib

/-!
# Compact-open topology for partial maps
https://mathoverflow.net/questions/460020
We compare the proposed topology with Joseph Van Name's restriction construction
on open domains with compact-open fibres, and with his graph suggestion.
We use Vietoris on all subsets since graphs need not be closed.
-/

open Set TopologicalSpace
namespace OMA.S_mo_460020_c2

abbrev partialTarget (Y : Type) [TopologicalSpace Y] : TopologicalSpace (Option Y) where
  IsOpen U := IsOpen (Option.some ⁻¹' U) ∧ (none ∈ U → U = univ)
  isOpen_univ := ⟨by simp, fun _ => rfl⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, fun h => by
    rw [hU.2 h.1, hV.2 h.2, univ_inter]⟩
  isOpen_sUnion H hH := ⟨by
    rw [preimage_sUnion]
    exact isOpen_iUnion fun U => isOpen_iUnion fun hU => (hH U hU).1,
    fun h => by
      obtain ⟨U, hU, hn⟩ := mem_sUnion.1 h
      apply eq_univ_of_univ_subset
      rw [← (hH U hU).2 hn]
      exact subset_sUnion_of_mem hU⟩

noncomputable def totalize {X Y : Type} (D : Set X) (f : D → Y) (x : X) : Option Y := by
  classical
  exact if h : x ∈ D then some (f ⟨x, h⟩) else none

variable (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]

structure PartialMap where
  dom : Set X
  op : IsOpen dom
  val : C(dom, Y)

variable {X Y}

def ExtendsMap (f g : PartialMap X Y) : Prop :=
  ∀ x : f.dom, ∃ h : x.val ∈ g.dom, g.val ⟨x.val, h⟩ = f.val x

def patch (K : Set X) (U : Set Y) : Set (PartialMap X Y) :=
  {f | ∀ x ∈ K, ∃ h : x ∈ f.dom, f.val ⟨x, h⟩ ∈ U}

def graph (f : PartialMap X Y) : Set (X × Y) :=
  range fun x : f.dom => (x.val, f.val x)

variable (X Y)

/-- Compact-open subbasis after discarding the trivial whole-target test. -/
def proposed : TopologicalSpace (PartialMap X Y) :=
  generateFrom {s | ∃ K U, IsCompact K ∧ IsOpen U ∧ s = patch K U}

/-- Open on each fixed domain and upward closed under extension. -/
def restriction : TopologicalSpace (PartialMap X Y) where
  IsOpen s := (∀ D (h : IsOpen (D : Set X)),
    IsOpen {u : C(D, Y) | (⟨D, h, u⟩ : PartialMap X Y) ∈ s}) ∧
    ∀ f ∈ s, ∀ g, ExtendsMap f g → g ∈ s
  isOpen_univ := ⟨fun _ _ => isOpen_univ, fun _ _ _ _ => trivial⟩
  isOpen_inter s t hs ht := ⟨fun D h => (hs.1 D h).inter (ht.1 D h),
    fun f hf g e => ⟨hs.2 f hf.1 g e, ht.2 f hf.2 g e⟩⟩
  isOpen_sUnion S hS := by
    constructor
    · intro D h
      change IsOpen ((fun u : C(D, Y) => (⟨D, h, u⟩ : PartialMap X Y)) ⁻¹' ⋃₀ S)
      rw [preimage_sUnion]
      exact isOpen_iUnion fun s => isOpen_iUnion fun hs => (hS s hs).1 D h
    · intro f hf g e
      obtain ⟨s, hs, h⟩ := mem_sUnion.mp hf
      exact mem_sUnion.mpr ⟨s, hs, (hS s hs).2 f h g e⟩

def vietoris : TopologicalSpace (PartialMap X Y) :=
  generateFrom {s | ∃ W : Set (X × Y), IsOpen W ∧
    (s = {f | (graph f ∩ W).Nonempty} ∨ s = {f | graph f ⊆ W})}

theorem main :
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (D : Set X) (f : D → Y),
      let _ : TopologicalSpace (Option Y) := partialTarget Y
      Continuous (totalize D f) ↔ IsOpen D ∧ Continuous f) ∧
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
      restriction X Y ≤ proposed X Y ∧
      (∀ W : Set (X × Y), IsOpen W →
        (proposed X Y).IsOpen {f | (graph f ∩ W).Nonempty}) ∧
      (Nonempty X → Nonempty Y → ¬ restriction X Y ≤ vietoris X Y)) ∧
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [Nonempty Y],
      restriction X Y = proposed X Y ↔ ∀ D : Set X, IsOpen D → IsCompact D) := by
  sorry

end OMA.S_mo_460020_c2
