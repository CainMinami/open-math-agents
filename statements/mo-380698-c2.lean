-- corrects: mo-380698
import Mathlib

/-!
Action on a torus, https://mathoverflow.net/questions/380698
Credit: @pankajarm

The question: an involution of `T^{2n}` has a closed connected `n`-manifold `N` as fixed point set;
is `N` homeomorphic to `T^n`? `main` is a partial answer: it says yes for the involutions that are
affine in some coordinates. Let `X` be homeomorphic to the torus `T^m = (ℝ/ℤ)^m`, and let `σ` be an
involution of `X` which in these coordinates is `x ↦ A x + b` with an integer matrix `A`. If the
fixed point set of `σ` is connected (and nonempty), then it is homeomorphic to a torus `T^d`, where
`d` is the rank of the lattice of integer vectors fixed by `A`. No dimension is assumed: if the fixed
set is an `n`-manifold then `d = n` by invariance of domain, which is not part of `main`.
Involutions that are not conjugate to affine ones stay open here.
-/

namespace OMA.S_mo_380698_c2

/-- The torus `(ℝ/ℤ)^m`. -/
abbrev Torus (m : ℕ) : Type := Fin m → UnitAddCircle

/-- The affine self-map `x ↦ A x + b` of the torus, for an integer matrix `A`. -/
def affine {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (b : Torus m) (x : Torus m) : Torus m :=
  fun i => ∑ j, A i j • x j + b i

/-- The connected fixed point set of an affine involution of a torus is a torus. -/
theorem main : ∀ (m : ℕ) (X : Type) [TopologicalSpace X] (e : X ≃ₜ Torus m) (σ : X → X)
    (A : Matrix (Fin m) (Fin m) ℤ) (b : Torus m),
    Function.Involutive σ → (∀ x, e (σ x) = affine A b (e x)) →
    IsConnected {x | σ x = x} →
    Nonempty ({x // σ x = x} ≃ₜ
      Torus (Module.finrank ℤ (LinearMap.ker (Matrix.toLin' A - LinearMap.id)))) := by
  sorry

end OMA.S_mo_380698_c2
