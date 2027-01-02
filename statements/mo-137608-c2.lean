-- corrects: mo-137608
import Mathlib

/-!
# Extending a vector bundle
https://mathoverflow.net/questions/137608

We use the transition-function presentation of continuous vector bundles.
For GL(n), g i j sends coordinates in chart j to coordinates in chart i.
No conditions are imposed on values off an overlap. The criterion applies to
all topological embeddings, in particular to embedded manifolds.

The fixed target below is a model for encoding bundles by maps. A point
has a nonempty set of active indices and frame labels. Only relative
frames on active pairs are observable in its topology. In particular
the labels themselves need not vary continuously. We ask for extension
of *some* representing map, without assuming a closed embedding or a
homotopy extension property.
-/
namespace OMA.S_mo_137608_c2

structure Atlas (X I G : Type) [TopologicalSpace X] [Group G] [TopologicalSpace G] where
  U : I → Set X
  op : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  g : I → I → X → G
  cont : ∀ i j, ContinuousOn (g i j) (U i ∩ U j)
  coc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x

structure FrameSpace (A G : Type) where
  active : Set A
  inhabitedSet : active.Nonempty
  label : A → G

variable {N M I J A G : Type} [TopologicalSpace N] [TopologicalSpace M]
  [Group G] [TopologicalSpace G]

def patch (a : A) : Set (FrameSpace A G) := {p | a ∈ p.active}

def ratio (a b : A) (p : FrameSpace A G) : G := p.label a * (p.label b)⁻¹

def subbasis (A G : Type) [Group G] [TopologicalSpace G] : Set (Set (FrameSpace A G)) :=
  {s | (∃ a, s = patch a) ∨
    ∃ (a b : A) (t : Set G), IsOpen t ∧ s = (patch a ∩ patch b) ∩ ratio a b ⁻¹' t}

instance : TopologicalSpace (FrameSpace A G) :=
  TopologicalSpace.generateFrom (subbasis A G)

/-- An isomorphism to the pullback, in mixed coordinates from the two covers.
The matrices h i a send V-coordinates to ambient coordinates. -/
def Matches (V : Atlas N I G) (e : N → M) (U : J → Set M) (g : J → J → M → G) : Prop :=
  ∃ h : I → J → N → G,
    (∀ i a, ContinuousOn (h i a) (V.U i ∩ e ⁻¹' U a)) ∧
    ∀ i j a b x, x ∈ V.U i → x ∈ V.U j → e x ∈ U a → e x ∈ U b →
      h i a x * V.g i j x = g a b (e x) * h j b x

def Extends (V : Atlas N I G) (e : N → M) : Prop :=
  ∃ (K : Type) (W : Atlas M K G), Matches V e W.U W.g

def Represents (V : Atlas N I G) (f : N → FrameSpace A G) : Prop :=
  Continuous f ∧ Matches V f patch ratio

/-- An ordinary continuous map extension criterion, and the retract case. -/
theorem main : ∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] (n : ℕ)
    (N M I : Type) [TopologicalSpace N] [TopologicalSpace M]
    (e : N → M), Topology.IsEmbedding e →
    ∀ V : Atlas N I (Matrix.GeneralLinearGroup (Fin n) 𝕜),
    (Extends V e ↔ ∃ f : N → FrameSpace M (Matrix.GeneralLinearGroup (Fin n) 𝕜),
      Represents V f ∧ ∃ F : M → FrameSpace M (Matrix.GeneralLinearGroup (Fin n) 𝕜),
        Continuous F ∧ F ∘ e = f) ∧
    ((∃ r : M → N, Continuous r ∧ Function.LeftInverse r e) → Extends V e) := by sorry

end OMA.S_mo_137608_c2
