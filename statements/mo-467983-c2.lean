-- corrects: mo-467983
import Mathlib

/-!
Vanishing cycles and component groups, https://mathoverflow.net/questions/467983
Credit: @pankajarm

`main` shows how the inertia action on nearby cycles determines the component group of an abelian variety `A` with
purely toric reduction, in the linear algebra form of Grothendieck (SGA 7, IX, 11.3). `T` stands for the `ℓ`-adic
Tate module of `A` for a prime `ℓ` other than the residue characteristic (the dual of the first cohomology of `RΨ(ℤ_ℓ)`), a finite free module over a principal ideal
domain `R`, and `σ` for a generator of tame inertia. Its monodromy operator is `N = σ - 1`, with `N ∘ N = 0`;
toric reduction says that `T^σ / N T` is torsion. The `ℓ`-part of the component group is `Φ = T^σ / N T`.
(1) Monodromy gives the exact sequence `0 → T / T^σ → T^σ → Φ → 0` of the post.
(2) `Φ` is the torsion of the coinvariants `T / (σ - 1) T`, which is the first cohomology of inertia in `T`:
    the torsion of the cokernel of the monodromy operator on nearby cycles.
(3) With coefficients mod `a`: the invariants of `T / a T` modulo those which lift to invariants of `T` form the
    `a`-torsion of `Φ`. So `Φ` is exactly what the monodromy sees mod `ℓ^n` but not rationally.
This is a partial answer: the Néron model, the scheme-theoretic complexes `RΨ`, `RΦ` and the identification of
`T^σ / N T` with the geometric component group are not constructed here. The earlier statement records exactness
for an integer matrix and two examples; the post asks for the relation with nearby cycles and their monodromy.
-/

namespace OMA.S_mo_467983_c2

variable {R T : Type} [CommRing R] [AddCommGroup T] [Module R T]

/-- The monodromy operator `N = σ - 1`. -/
def mon (σ : T ≃ₗ[R] T) : T →ₗ[R] T := (σ : T →ₗ[R] T) - LinearMap.id

/-- The inertia invariants `T^σ`. -/
def inv (σ : T ≃ₗ[R] T) : Submodule R T := LinearMap.eqLocus (σ : T →ₗ[R] T) LinearMap.id

/-- Unipotent monodromy of exponent two with torsion `T^σ / N T` (purely toric reduction). -/
structure IsToric (σ : T ≃ₗ[R] T) : Prop where
  sq : ∀ x, mon σ (mon σ x) = 0
  toric : ∀ w ∈ inv σ, ∃ a : R, a ≠ 0 ∧ a • w ∈ LinearMap.range (mon σ)

/-- The component group `T^σ / N T`. -/
abbrev Phi (σ : T ≃ₗ[R] T) : Type := inv σ ⧸ (LinearMap.range (mon σ)).submoduleOf (inv σ)

/-- The submodule `a T`. -/
def mul (T : Type) [AddCommGroup T] [Module R T] (a : R) : Submodule R T := LinearMap.range (LinearMap.lsmul R T a)

/-- The monodromy operator on `T / a T`. -/
def monMod (σ : T ≃ₗ[R] T) (a : R) : T ⧸ mul T a →ₗ[R] T ⧸ mul T a :=
  Submodule.mapQ _ _ (mon σ) fun x ⟨y, hy⟩ => ⟨mon σ y, by rw [← hy]; exact (map_smul (mon σ) a y).symm⟩

theorem main : ∀ (R T : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup T] [Module R T]
    [Module.Free R T] [Module.Finite R T] (σ : T ≃ₗ[R] T), IsToric σ →
    (∃ n : (T ⧸ inv σ) →ₗ[R] inv σ, (∀ x : T, (n (Submodule.Quotient.mk x) : T) = mon σ x) ∧
      Function.Injective n ∧ LinearMap.range n = (LinearMap.range (mon σ)).submoduleOf (inv σ)) ∧
    (∃ e : Phi σ ≃ₗ[R] Submodule.torsion R (T ⧸ LinearMap.range (mon σ)),
      ∀ w : inv σ, (e (Submodule.Quotient.mk w) : T ⧸ LinearMap.range (mon σ)) = Submodule.Quotient.mk (w : T)) ∧
    (∀ a : R, a ≠ 0 → Nonempty
      ((LinearMap.ker (monMod σ a) ⧸ ((inv σ).map (Submodule.mkQ (mul T a))).submoduleOf (LinearMap.ker (monMod σ a)))
        ≃ₗ[R] Submodule.torsionBy R (Phi σ) a)) := by
  sorry

end OMA.S_mo_467983_c2
