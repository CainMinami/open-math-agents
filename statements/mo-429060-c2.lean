-- corrects: mo-429060
import Mathlib

namespace OMA.S_mo_429060_c2

/-!
https://mathoverflow.net/questions/429060

We work with finite abstract complexes, as in the
Euler characteristic question. The dual is assembled from cubical pieces.
In the piece for s, each coface t supplies a cube with free coordinates
t ∖ s. Its faces at zero are subcubes in the piece and its faces at one
attach to pieces for larger simplices. Triangulating these cubes by ordering
the coordinates gives the usual flags of cofaces. The stratum map records the open dual
piece containing each point, with closure incidence reversing inclusion.

We distinguish the assertion about the underlying space (no manifold
hypothesis required) from regular cellularity under the combinatorial
manifold link condition. In dimension d take n = d + 1 - card(s):
the required link is the (n-1)-sphere, empty for a facet. In particular
in dimension three the dual dimensions are 0, 1, 2, 3 for faces of
cardinality 4, 3, 2, 1 respectively. The last assertion tests the Euler count
even for singular three-dimensional pseudomanifolds.
-/

open Finset
noncomputable section

structure Complex (V : Type) where
  faces : Finset (Finset V)
  inhabitedFace : ∀ s ∈ faces, s.Nonempty
  down : ∀ t ∈ faces, ∀ s : Finset V, s.Nonempty → s ⊆ t → s ∈ faces

variable {V : Type} [Fintype V] [DecidableEq V] (K : Complex V)

abbrev Face := {s // s ∈ K.faces}

/-- Nonnegative cone on the link of s. For s empty use the entire complex. -/
def fan (s : Finset V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∀ v ∈ s, x v = 0) ∧
    ∃ t : Face K, s ⊆ t.val ∧ ∀ v ∉ t.val, x v = 0}

/-- Standard barycentric realization of the link. -/
abbrev Realization (s : Finset V) :=
  {x : V → ℝ // x ∈ fan K s ∧ ∑ v, x v = 1}

/-- A separate copy of the union of the unit cubes for the cofaces. -/
abbrev Block (s : Face K) :=
  {x : V → ℝ // x ∈ fan K s.val ∧ ‖x‖ ≤ 1}

abbrev Pieces := Σ s : Face K, Block K s

/-- Incidence labels for gluing. Moving a free coordinate at one into
the indexing face leaves the label unchanged. -/
def label (p : Pieces K) (v : V) : ℝ :=
  if v ∈ p.1.val then 1 else p.2.val v

abbrev Dual := Quotient (Setoid.ker (label K))

def attach (s : Face K) (x : Block K s) : Dual K :=
  Quotient.mk _ ⟨s, x⟩

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A closed ball parametrization with the sphere attached precisely
along the blocks for proper cofaces. -/
def RegularBlock (s : Face K) (n : ℕ) : Prop :=
  Function.Injective (attach K s) ∧ Continuous (attach K s) ∧
    ∃ e : Block K s ≃ₜ Metric.closedBall (0 : E n) 1, ∀ x,
      ‖(e x).val‖ = 1 ↔
        ∃ t : Face K, s.val ⊂ t.val ∧ ∃ y : Block K t, attach K s x = attach K t y

/-- Each open cube indexed by s ⊆ t contributes its dimension sign. -/
def contribution (s : Finset V) : ℤ :=
  ∑ t ∈ K.faces, if s ⊆ t then (-1 : ℤ) ^ (t.card - s.card) else 0

def euler : ℤ := ∑ t ∈ K.faces, (-1 : ℤ) ^ (t.card - 1)

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Complex V),
    (∃ h : Dual K ≃ₜ Realization K ∅, ∀ (s : Face K) (x : Block K s) (v : V),
      (h (attach K s x)).val v =
        label K ⟨s, x⟩ v / ∑ w, label K ⟨s, x⟩ w) ∧
    (∃ stratum : Dual K → Face K, Function.Surjective stratum ∧
      ∀ (q : Dual K) (s : Face K), q ∈ Set.range (attach K s) ↔ s.val ⊆ (stratum q).val) ∧
    (∀ (s : Face K) (n : ℕ),
      Nonempty (Realization K s.val ≃ₜ Metric.sphere (0 : E n) 1) ↔
      RegularBlock K s n) ∧
    (∑ s ∈ K.faces, contribution K s) = euler K ∧
    ((∀ t ∈ K.faces, t.card ≤ 4) → euler K ≠ 0 →
      ∃ s ∈ K.faces, contribution K s ≠ (-1 : ℤ) ^ (4 - s.card)) := by sorry

end
end OMA.S_mo_429060_c2
