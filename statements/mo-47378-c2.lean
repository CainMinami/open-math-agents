-- corrects: mo-47378
import Mathlib

/-!
# Dualizability (snake identities) for finite free modules over a commutative ring

Source: https://mathoverflow.net/questions/47378
Credit: @Kay0k1, @yhay81

The parent statement `mo-47378` reduced the snake identities to the coordinate `simp` tautology
`∑ i, x i * (if i = j then 1 else 0) = x j`, without constructing the evaluation map,
coevaluation map, or tensor-product compositions.

This corrected edition constructs the genuine evaluation map
`ev : Module.Dual R (Fin n → R) ⊗[R] (Fin n → R) →ₗ[R] R` and coevaluation map
`coev : R →ₗ[R] (Fin n → R) ⊗[R] Module.Dual R (Fin n → R)` for every commutative ring `R`
and `n : ℕ`, and states both snake (zig-zag) identities as equalities of `R`-linear maps on
`Fin n → R` and `Module.Dual R (Fin n → R)`.

Not covered: higher-categorical (`n`-vector space / `n`-dualizability) generalizations beyond
`n = 1` over a point base.
-/

namespace OMA.S_mo_47378_c2

open scoped TensorProduct

/-- Canonical evaluation `M* ⊗[R] M →ₗ[R] R` for `M = Fin n → R`. -/
noncomputable def ev (R : Type) [CommRing R] (n : ℕ) :
    Module.Dual R (Fin n → R) ⊗[R] (Fin n → R) →ₗ[R] R :=
  TensorProduct.lift (LinearMap.id : Module.Dual R (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] R)

/-- Canonical coevaluation `R →ₗ[R] M ⊗[R] M*` for `M = Fin n → R`,
sending `1 ↦ ∑ i, e_i ⊗ e_i*`. -/
noncomputable def coev (R : Type) [CommRing R] (n : ℕ) :
    R →ₗ[R] (Fin n → R) ⊗[R] Module.Dual R (Fin n → R) :=
  LinearMap.toSpanSingleton R _
    (∑ i : Fin n, Pi.single i (1 : R) ⊗ₜ[R] (LinearMap.proj i : Module.Dual R (Fin n → R)))

/-- Both snake (zig-zag) identities for the dual pair `(Fin n → R, Module.Dual R (Fin n → R))`
over any commutative ring `R`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (n : ℕ),
      let M := Fin n → R
      let D := Module.Dual R M
      (TensorProduct.rid R M).toLinearMap ∘ₗ
        LinearMap.lTensor M (ev R n) ∘ₗ
        (TensorProduct.assoc R M D M).toLinearMap ∘ₗ
        LinearMap.rTensor M (coev R n) ∘ₗ
        (TensorProduct.lid R M).symm.toLinearMap = LinearMap.id ∧
      (TensorProduct.lid R D).toLinearMap ∘ₗ
        LinearMap.rTensor D (ev R n) ∘ₗ
        (TensorProduct.assoc R D M D).symm.toLinearMap ∘ₗ
        LinearMap.lTensor D (coev R n) ∘ₗ
        (TensorProduct.rid R D).symm.toLinearMap = LinearMap.id := by
  sorry

end OMA.S_mo_47378_c2
