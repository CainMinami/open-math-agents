-- corrects: mo-135393
import Mathlib

/-!
Spaces that never separate the Hilbert cube, https://mathoverflow.net/questions/135393
Credit: @pankajarm
This is a partial answer: it gives one class of spaces with the property asked for. Let Q = [0,1]^ℕ.
(1) If X has fewer than continuum many points (for instance X countable), then for every embedding e of X in Q the
complement of e(X) is path-connected. The image is not assumed closed; for finite dimensional X with non-closed image
the question only has that the complement is connected.
(2) The bound on the cardinality is sharp: Q, which has exactly continuum many points, embeds in Q with disconnected
complement (as the slice x_0 = 1/2).
Spaces with at least continuum many points, in particular infinite dimensional compacta, are not covered.
-/

namespace OMA.S_mo_135393_c2

/-- The Hilbert cube with the product topology. -/
abbrev Q : Type := ℕ → unitInterval

/-- Every embedding of `X` in the Hilbert cube has path-connected complement. -/
def NeverSeparates (X : Type) [TopologicalSpace X] : Prop :=
  ∀ e : X → Q, Topology.IsEmbedding e → IsPathConnected (Set.range e)ᶜ

theorem main :
    (∀ (X : Type) [TopologicalSpace X], Cardinal.mk X < Cardinal.continuum → NeverSeparates X) ∧
    Cardinal.mk Q = Cardinal.continuum ∧
    ∃ e : Q → Q, Topology.IsEmbedding e ∧ ¬ IsConnected (Set.range e)ᶜ := by sorry

end OMA.S_mo_135393_c2
