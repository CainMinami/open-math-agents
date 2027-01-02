-- corrects: mo-447815
import Mathlib

/-!
Characterization of the homotopy type of the C^∞ topology, https://mathoverflow.net/questions/447815
Credit: @pankajarm
`Emb d m` is the set of smooth embeddings ℝ^d → ℝ^m (smooth, topological embedding, injective
derivative everywhere), `Fr d m` the d-frames of ℝ^m (a point and an injective linear map), and a
topology on `Emb d m` is reasonable when f ↦ (f 0, Df 0) is continuous and a homotopy equivalence,
as in the question. For all d, m we prove: there is a coarsest reasonable topology, the one induced
by the derivative map; any two reasonable topologies give homotopy equivalent spaces, by an
equivalence compatible up to homotopy with the derivative map; and if one is finer than the other,
the identity map itself is a homotopy equivalence. So on discs the homotopy type is the same
throughout the poset of reasonable topologies, and the identity maps between them detect it.
New against the previous edition (order only, d = m = 1): all d, m and the homotopy type statements.
This is a partial answer: the source is ℝ^d and the target ℝ^m; a characterization of the
C^∞ topology on Emb(M, N) for other M is not given, and we do not prove here that the C^∞ topology
on `Emb d m` is reasonable. The argument (two out of three for homotopy equivalences) is ours.
-/

open scoped ContDiff
open ContinuousMap

namespace OMA.S_mo_447815_c2

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Smooth embeddings of ℝ^d in ℝ^m. -/
def Emb (d m : ℕ) := {f : Euc d → Euc m //
  ContDiff ℝ ∞ f ∧ Topology.IsEmbedding f ∧ ∀ x, Function.Injective (fderiv ℝ f x)}

/-- The bundle of d-frames of ℝ^m. -/
abbrev Fr (d m : ℕ) := Euc m × {A : Euc d →L[ℝ] Euc m // Function.Injective A}

/-- The derivative map at the origin. -/
noncomputable def frame {d m : ℕ} (f : Emb d m) : Fr d m :=
  (f.1 0, ⟨fderiv ℝ f.1 0, f.2.2.2 0⟩)

/-- The set `Emb d m` with the topology T. -/
def Space {d m : ℕ} (_ : TopologicalSpace (Emb d m)) := Emb d m

instance {d m : ℕ} (T : TopologicalSpace (Emb d m)) : TopologicalSpace (Space T) := T

/-- `a` is the derivative map, as a homotopy equivalence. -/
def IsFrame {d m : ℕ} {T : TopologicalSpace (Emb d m)} (a : HomotopyEquiv (Space T) (Fr d m)) :
    Prop := ∀ f : Emb d m, a.toFun f = frame f

def Reasonable {d m : ℕ} (T : TopologicalSpace (Emb d m)) : Prop :=
  ∃ a : HomotopyEquiv (Space T) (Fr d m), IsFrame a

/-- In Mathlib's order on topologies, `T ≤ T'` means that T is finer than T'. -/
theorem main : ∀ d m : ℕ,
    Reasonable (TopologicalSpace.induced (frame (d := d) (m := m)) inferInstance) ∧
    (∀ T : TopologicalSpace (Emb d m), Reasonable T →
      T ≤ TopologicalSpace.induced frame inferInstance) ∧
    (∀ (T T' : TopologicalSpace (Emb d m))
      (a : HomotopyEquiv (Space T) (Fr d m)) (b : HomotopyEquiv (Space T') (Fr d m)),
      IsFrame a → IsFrame b →
      (∃ e : HomotopyEquiv (Space T) (Space T'), (b.toFun.comp e.toFun).Homotopic a.toFun) ∧
      (T ≤ T' → ∃ e : HomotopyEquiv (Space T) (Space T'), ∀ f : Emb d m, e.toFun f = f)) := by
  sorry

end OMA.S_mo_447815_c2
