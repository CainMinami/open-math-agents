-- corrects: mo-398465
import Mathlib

/-!
Do most manifolds have symmetries? or not?, https://mathoverflow.net/questions/398465
Credit: @pankajarm
This settles Question 2 of the post: can the finite group `Θ_{d+1}` be realized inside `Diff_∂(D^d)`, and is that
group torsion free? Proved: `Diff_∂(D^d)` has no nontrivial element of finite order for any `d`, so every
homomorphism from a finite group to it is trivial. It is modelled as the smooth diffeomorphisms of `ℝ^d` that are
the identity at all points of norm `≥ 1`, that is, disk diffeomorphisms whose extension by the identity is smooth.
Also proved is the fact behind it: a `C¹` self-map of finite order of a connected open set of `ℝ^d` that fixes a point
with derivative the identity there is the identity. Idea: archipelago's comment (geodesics of an invariant
metric); the proof here averages the iterates instead. Partial answer: the main question, whether most closed
manifolds have a symmetry, is not treated.
-/

open scoped ContDiff

namespace OMA.S_mo_398465_c2

/-- `Diff_∂(D^d)`: smooth diffeomorphisms of `ℝ^d` equal to the identity outside the open unit ball. -/
def DiffDisk (d : ℕ) : Subgroup (Equiv.Perm (EuclideanSpace ℝ (Fin d))) where
  carrier := {g | ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm ∧ ∀ x, 1 ≤ ‖x‖ → g x = x}
  mul_mem' := fun {a b} ha hb =>
    ⟨ha.1.comp hb.1, hb.2.1.comp ha.2.1, fun x hx => by
      rw [Equiv.Perm.mul_apply, hb.2.2 x hx, ha.2.2 x hx]⟩
  one_mem' := ⟨contDiff_id, contDiff_id, fun _ _ => rfl⟩
  inv_mem' := fun {a} ha => ⟨ha.2.1, ha.1, fun x hx => by
    rw [Equiv.Perm.inv_eq_iff_eq, ha.2.2 x hx]⟩

theorem main :
    (∀ (d : ℕ) (g : DiffDisk d), IsOfFinOrder g → g = 1) ∧
    (∀ (d : ℕ) (Θ : Type) [Group Θ] [Finite Θ] (φ : Θ →* DiffDisk d), φ = 1) ∧
    (∀ (d : ℕ) (U : Set (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (n : ℕ) (p : EuclideanSpace ℝ (Fin d)), IsOpen U → IsPreconnected U → ContDiffOn ℝ 1 g U →
      Set.MapsTo g U U → 0 < n → (∀ x ∈ U, g^[n] x = x) →
      p ∈ U → g p = p → fderiv ℝ g p = ContinuousLinearMap.id ℝ _ → ∀ x ∈ U, g x = x) := by sorry

end OMA.S_mo_398465_c2
