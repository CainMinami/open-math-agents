-- corrects: mo-33666
import Mathlib

/-!
Representations of `GL_n(F_q)`: decomposition of tensor products, https://mathoverflow.net/questions/33666
(asked by Pooja Singla)
Credit: @pankajarm
This is a partial answer. `K` is a finite field and all representations are finite dimensional over `ℂ`. We prove:
(1) every irreducible `V` has a unique central character `ω : Kˣ → ℂˣ`, by which the scalar matrices act;
(2) selection rule: `U` can occur in `V ⊗ W` only if `ω_U = ω_V ω_W`;
(3) for irreducible `V`, `W` and every character `ψ` of `Kˣ`, the one-dimensional representation `ψ ∘ det` occurs in
`V ⊗ W` exactly once if `V ≅ W* ⊗ (ψ ∘ det)`, and does not occur otherwise;
(4) twisting by `ψ ∘ det` does not change multiplicities: `[V ψ ⊗ W : U ψ] = [V ⊗ W : U]`.
Not covered: the multiplicity of an irreducible `U` of dimension greater than 1 in general. The earlier formal version
was the inner product formula for characters, which holds for every finite group and uses nothing about `GL_n(F_q)`.
-/

namespace OMA.S_mo_33666_c2

open CategoryTheory MonoidalCategory Matrix

/-- The scalar matrices act on `V` through the character `ω` of `Kˣ`. -/
def HasCentralChar {K : Type} [Field K] {n : ℕ} (V : FDRep ℂ (GL (Fin n) K)) (ω : Kˣ →* ℂˣ) : Prop :=
  ∀ a : Kˣ, V.ρ (GeneralLinearGroup.scalar (Fin n) a) = (ω a : ℂ) • LinearMap.id

/-- The one-dimensional representation `g ↦ ψ (det g)`. -/
noncomputable def detRep {K : Type} [Field K] (n : ℕ) (ψ : Kˣ →* ℂˣ) : FDRep ℂ (GL (Fin n) K) :=
  FDRep.of (V := ℂ) ((algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp
    ((Units.coeHom ℂ).comp (ψ.comp GeneralLinearGroup.det)))

/-- The dual representation. -/
noncomputable def dualRep {K : Type} [Field K] {n : ℕ} (V : FDRep ℂ (GL (Fin n) K)) :
    FDRep ℂ (GL (Fin n) K) := FDRep.of (Representation.dual V.ρ)

open Classical in
theorem main : ∀ (K : Type) [Field K] [Fintype K] (n : ℕ),
    (∀ V : FDRep ℂ (GL (Fin n) K), Simple V → ∃! ω : Kˣ →* ℂˣ, HasCentralChar V ω) ∧
    (∀ (U V W : FDRep ℂ (GL (Fin n) K)) (ωU ωV ωW : Kˣ →* ℂˣ),
      HasCentralChar U ωU → HasCentralChar V ωV → HasCentralChar W ωW →
      Module.finrank ℂ (U ⟶ V ⊗ W) ≠ 0 → ωU = ωV * ωW) ∧
    (∀ (V W : FDRep ℂ (GL (Fin n) K)) (ψ : Kˣ →* ℂˣ), Simple V → Simple W →
      Module.finrank ℂ (detRep n ψ ⟶ V ⊗ W) =
        if Nonempty (V ≅ dualRep W ⊗ detRep n ψ) then 1 else 0) ∧
    (∀ (U V W : FDRep ℂ (GL (Fin n) K)) (ψ : Kˣ →* ℂˣ),
      Module.finrank ℂ (U ⊗ detRep n ψ ⟶ (V ⊗ detRep n ψ) ⊗ W) =
        Module.finrank ℂ (U ⟶ V ⊗ W)) := by sorry

end OMA.S_mo_33666_c2
