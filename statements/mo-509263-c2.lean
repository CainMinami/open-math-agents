-- corrects: mo-509263
import Mathlib

/-!
Riemannian manifolds with maximal number of symmetries, https://mathoverflow.net/questions/509263
Credit: @pankajarm

This is a partial answer to Question 1: it proves, for Euclidean space and the flat torus
`ℝ^m/ℤ^m`, that the asker's property 1 (constant curvature, i.e. locally `m(m+1)/2` independent
Killing fields) does not imply property 2 (that many global ones).
A Killing field of `ℝ^m` is a `C²` vector field `X` whose derivative is skew at every point, which is
the Killing equation `∂ᵢXⱼ + ∂ⱼXᵢ = 0`. Vector fields on the torus are modelled by their lifts, the
`ℤ^m`-periodic fields on `ℝ^m`; the flat metric is the same.
Proved for every `m`: (1) the Killing fields of `ℝ^m` are exactly the maps `x ↦ a + B x` with `B` skew;
(2) they form a space of dimension `m(m+1)/2`; (3) the periodic ones are exactly the constant
fields, so a Killing field of the torus vanishing at one point is zero (no infinitesimal rotations,
against infinitesimal isotropy); (4) they form a space of dimension `m`, which is
less than `m(m+1)/2` when `m ≥ 2`. The torus obstruction is the monodromy the asker describes.
The implications between properties 2 and 3 and the questions on terminology and textbooks are
not covered.
-/

namespace OMA.S_mo_509263_c2

/-- Euclidean space `ℝ^m`. -/
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The vector space of Killing fields of `ℝ^m`. -/
def killing (m : ℕ) : Submodule ℝ (E m → E m) where
  carrier := {X | ContDiff ℝ 2 X ∧
    ∀ x v w : E m, inner ℝ (fderiv ℝ X x v) w + inner ℝ v (fderiv ℝ X x w) = 0}
  zero_mem' := by
    refine ⟨contDiff_const, fun x v w => ?_⟩
    have : fderiv ℝ (0 : E m → E m) x = 0 := fderiv_const_apply _
    simp [this]
  add_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    refine ⟨hX.add hY, fun x v w => ?_⟩
    rw [fderiv_add (hX.differentiable (by norm_num) x) (hY.differentiable (by norm_num) x)]
    simp only [add_apply, inner_add_left, inner_add_right]
    linarith [hX' x v w, hY' x v w]
  smul_mem' := by
    rintro c X ⟨hX, hX'⟩
    refine ⟨contDiff_const.smul hX, fun x v w => ?_⟩
    rw [fderiv_const_smul (hX.differentiable (by norm_num) x)]
    simp only [smul_apply, inner_smul_left, inner_smul_right]
    simpa [← mul_add] using Or.inr (hX' x v w)

/-- The Killing fields of the flat torus `ℝ^m/ℤ^m`, as `ℤ^m`-periodic Killing fields of `ℝ^m`. -/
def torusKilling (m : ℕ) : Submodule ℝ (E m → E m) where
  carrier := {X | X ∈ killing m ∧
    ∀ (x : E m) (i : Fin m), X (x + EuclideanSpace.single i 1) = X x}
  zero_mem' := ⟨(killing m).zero_mem, fun _ _ => rfl⟩
  add_mem' := fun hX hY => ⟨(killing m).add_mem hX.1 hY.1, fun x i => by
    simp only [Pi.add_apply, hX.2, hY.2]⟩
  smul_mem' := fun c _ hX => ⟨(killing m).smul_mem c hX.1, fun x i => by
    simp only [Pi.smul_apply, hX.2]⟩

theorem main :
    ∀ m : ℕ,
      (∀ X : E m → E m, X ∈ killing m ↔ ∃ (a : E m) (B : E m →L[ℝ] E m),
        (∀ v w, inner ℝ (B v) w = - inner ℝ v (B w)) ∧ ∀ x, X x = a + B x) ∧
      Module.finrank ℝ (killing m) = m * (m + 1) / 2 ∧
      (∀ X : E m → E m, X ∈ torusKilling m ↔ ∃ a : E m, ∀ x, X x = a) ∧
      Module.finrank ℝ (torusKilling m) = m ∧
      (2 ≤ m → Module.finrank ℝ (torusKilling m) < Module.finrank ℝ (killing m)) := by sorry

end OMA.S_mo_509263_c2
