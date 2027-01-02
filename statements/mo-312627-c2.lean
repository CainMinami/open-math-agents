-- corrects: mo-312627
import Mathlib

/-!
Annihilation in algebras derived from a potential, https://mathoverflow.net/questions/312627
Credit: @pankajarm
The source asks whether the Jacobian algebra `A = k⟨x₁,...,xₙ⟩/(f₁,...,fₙ)` of a homogeneous potential
`w = ∑ xᵢ fᵢ = ∑ fᵢ xᵢ` can contain `g ≠ 0` with `xᵢ g = 0` for all `i`.
`main` settles this for all diagonal potentials `w = ∑ cᵢ xᵢ^(s+1)`, `fᵢ = cᵢ xᵢ^s`, in any number `n ≥ 1` of variables,
over any field and for every `s ≥ 2` (the source has `s ≥ 3`), zero coefficients allowed: such a `g` exists if and only
if `n = 1` and `c₁ ≠ 0`. In particular it never exists for `n = 2`, the main case of the source.
This is a partial answer: potentials that are not diagonal are not covered.
-/

namespace OMA.S_mo_312627_c2

/-- The relations `fᵢ = 0`. -/
def relations {k : Type} [Field k] {n : ℕ} (f : Fin n → FreeAlgebra k (Fin n)) :
    FreeAlgebra k (Fin n) → FreeAlgebra k (Fin n) → Prop := fun x y => ∃ i, x = f i ∧ y = 0

/-- The Jacobian algebra `k⟨x₁,...,xₙ⟩/(f₁,...,fₙ)`. -/
abbrev Jacobian {k : Type} [Field k] {n : ℕ} (f : Fin n → FreeAlgebra k (Fin n)) := RingQuot (relations f)

/-- The class of `xᵢ` in the Jacobian algebra. -/
noncomputable def gen {k : Type} [Field k] {n : ℕ} (f : Fin n → FreeAlgebra k (Fin n)) (i : Fin n) : Jacobian f :=
  RingQuot.mkRingHom (relations f) (FreeAlgebra.ι k i)

/-- `w` is a potential with partial derivatives `fᵢ`. -/
def IsPotential {k : Type} [Field k] {n : ℕ} (w : FreeAlgebra k (Fin n)) (f : Fin n → FreeAlgebra k (Fin n)) : Prop :=
  w = ∑ i, FreeAlgebra.ι k i * f i ∧ w = ∑ i, f i * FreeAlgebra.ι k i

theorem main : ∀ (k : Type) [Field k] (n s : ℕ), 1 ≤ n → 2 ≤ s → ∀ c : Fin n → k,
    IsPotential (∑ i, c i • FreeAlgebra.ι k i ^ (s + 1)) (fun i => c i • FreeAlgebra.ι k i ^ s) ∧
    ((∃ g : Jacobian (fun i => c i • FreeAlgebra.ι k i ^ s), g ≠ 0 ∧
        ∀ i, gen (fun i => c i • FreeAlgebra.ι k i ^ s) i * g = 0) ↔
      n = 1 ∧ ∀ i, c i ≠ 0) := by sorry

end OMA.S_mo_312627_c2
