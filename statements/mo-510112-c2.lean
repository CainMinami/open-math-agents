-- corrects: mo-510112
import Mathlib

namespace OMA.S_mo_510112_c2

variable {K : Type} [Field K] {d : ℕ} [NeZero d]

abbrev Point (K : Type) (d : ℕ) := Fin d → K

def plane (K : Type) [Field K] (d : ℕ) [NeZero d] : Submodule K (Point K d) :=
  LinearMap.ker (LinearMap.proj (0 : Fin d) : Point K d →ₗ[K] K)

def fiber (A : Matrix (Fin d) (Fin d) K) (n : ℕ) : Submodule K (Point K d) where
  carrier := {x | ∀ i < n, ((A ^ i).mulVec x) 0 = 0}
  zero_mem' := by intro i _; simp
  add_mem' := by
    intro x y hx hy i hi
    rw [Matrix.mulVec_add, Pi.add_apply, hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro c x hx i hi
    rw [Matrix.mulVec_smul, Pi.smul_apply, hx i hi, smul_zero]

def locus (K : Type) [Field K] (d : ℕ) [NeZero d] (n : ℕ) :
    Set (Matrix (Fin d) (Fin d) K × Point K d) :=
  {p | p.2 ∈ fiber p.1 n}

/-- Fibers are successive hyperplane cuts. The stable locus is swept out
by products of matrix stabilizers and subspaces of the coordinate plane. -/
theorem main :
    ∀ (K : Type) [Field K] (d : ℕ) [NeZero d],
    (∀ (A : Matrix (Fin d) (Fin d) K) (n : ℕ),
      fiber A (n+1) = plane K d ⊓ (fiber A n).comap A.mulVecLin ∧
      (Module.finrank K (fiber A (n+1)) < Module.finrank K (fiber A n) ∨
        ∀ m ≥ n, fiber A m = fiber A n)) ∧
    ∀ n ≥ d, locus K d n =
      ⋃ W : Submodule K (Point K d), ⋃ (_ : W ≤ plane K d),
        {A : Matrix (Fin d) (Fin d) K | ∀ x ∈ W, A.mulVec x ∈ W} ×ˢ
          (W : Set (Point K d)) := by sorry

end OMA.S_mo_510112_c2
