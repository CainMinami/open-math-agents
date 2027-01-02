-- corrects: mo-335201
import Mathlib

/-!
MathOverflow 335201. An identification by equivariance under a generated
Lie algebra. The two projections give adjoint actions on successive terms.
The graph of each codegeneracy is an invariant subspace for this action.
No Lie homomorphism assumption on a coface sum is needed.
-/
namespace OMA.S_mo_335201_c2
open CategoryTheory Simplicial

def EquivariantSpan {R U V : Type} [CommRing R] [LieRing U] [LieRing V]
    [LieAlgebra R U] [LieAlgebra R V]
    (s : U →ₗ[R] V) (D : V →ₗ[R] U) : Prop :=
  ∀ p ∈ LieSubalgebra.lieSpan R (U × V) (Set.range fun y => (D y, y)),
    ∀ x : U, s ⁅p.1, x⁆ = ⁅p.2, s x⁆

theorem main : ∀ (R : Type) [CommRing R] (A : CosimplicialObject (ModuleCat.{0} R))
    (L : ℕ → Type) [∀ n, LieRing (L n)] [∀ n, LieAlgebra R (L n)]
    (e : ∀ n, L n ≃ₗ[R] A.obj ⦋n⦌),
    let s := fun (n : ℕ) (i : Fin (n+1)) =>
      (e n).symm.toLinearMap.comp ((A.σ i).hom.comp (e (n+1)).toLinearMap)
    let d := fun (n : ℕ) (j : Fin (n+2)) =>
      (e (n+1)).symm.toLinearMap.comp ((A.δ j).hom.comp (e n).toLinearMap)
    (∀ (n : ℕ) (i : Fin (n+1)) (x : L (n+1)) (y : L n),
      ⁅s n i x, y⁆ = s n i ⁅x, d n i.castSucc y⁆ + s n i ⁅x, d n i.succ y⁆) ↔
    ∀ (n : ℕ) (i : Fin (n+1)),
      EquivariantSpan (s n i) (d n i.castSucc + d n i.succ) := by sorry

end OMA.S_mo_335201_c2
