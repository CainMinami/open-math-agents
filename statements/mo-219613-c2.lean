-- corrects: mo-219613
import Mathlib

/-!
An alternative Cauchy theorem on Hopf algebras, https://mathoverflow.net/questions/219613
Credit: @pankajarm
This is a partial answer: it settles Statements 1 and 2 of the question for the two Hopf ⋆-algebras of a finite group
`G`, the group algebra `ℂG` (Mathlib's Hopf algebra, with `g⋆ = g⁻¹`) and its dual `C(G)` (functions `G → ℂ` with
pointwise operations, `Δf(x,y) = f(xy)`, `Sf(x) = f(x⁻¹)`, `f⋆ = conj f`). `main` is about actual left coideal
⋆-subalgebras (`Δ(I) ⊆ A ⊗ I`) and Hopf ⋆-subalgebras (`Δ(B) ⊆ B ⊗ B`), all unital, inside these algebras.
Part 1: for a prime `p ∣ dim ℂG` there is a Hopf ⋆-subalgebra of `ℂG` of dimension `p`, and Statement 2 holds.
Part 2: Statement 2 holds for `C(G)`. Part 3: if `G` is simple, the only Hopf ⋆-subalgebras of `C(G)` are `ℂ1` and `C(G)`.
Part 4 (the example of Izumi and Ng quoted in the question): `2`, `3`, `5` divide `dim C(A₅)`, but `C(A₅)` has no Hopf
⋆-subalgebra of prime dimension, so Statement 1 fails there.
Statement 2 for Hopf C⋆-algebras that do not come from a group in this way is not covered.
-/

open scoped TensorProduct

namespace OMA.S_mo_219613_c2

/-- `I` is a left coideal ⋆-subalgebra for the comultiplication `Δ` and the involution `st`. -/
def IsLeftCoidealStar {A : Type} [Ring A] [Algebra ℂ A] (Δ : A →ₗ[ℂ] A ⊗[ℂ] A) (st : A → A)
    (I : Subalgebra ℂ A) : Prop :=
  (∀ x ∈ I, st x ∈ I) ∧
    ∀ x ∈ I, Δ x ∈ LinearMap.range (TensorProduct.map LinearMap.id I.toSubmodule.subtype)

/-- `B` is a Hopf ⋆-subalgebra for the comultiplication `Δ`, the antipode `S` and the involution `st`. -/
def IsHopfStar {A : Type} [Ring A] [Algebra ℂ A] (Δ : A →ₗ[ℂ] A ⊗[ℂ] A) (S st : A → A)
    (B : Subalgebra ℂ A) : Prop :=
  (∀ x ∈ B, st x ∈ B) ∧ (∀ x ∈ B, S x ∈ B) ∧
    ∀ x ∈ B, Δ x ∈ LinearMap.range (TensorProduct.map B.toSubmodule.subtype B.toSubmodule.subtype)

/-- The conclusion of Statement 2: left coideal ⋆-subalgebras `I ⊆ J` with `dim J = p · dim I`. -/
def HasRatio {A : Type} [Ring A] [Algebra ℂ A] (Δ : A →ₗ[ℂ] A ⊗[ℂ] A) (st : A → A) (p : ℕ) : Prop :=
  ∃ I J : Subalgebra ℂ A, IsLeftCoidealStar Δ st I ∧ IsLeftCoidealStar Δ st J ∧ I ≤ J ∧
    Module.finrank ℂ J = p * Module.finrank ℂ I

/-- The involution of `ℂG`: conjugate-linear with `g⋆ = g⁻¹`. -/
noncomputable def starCG {G : Type} [Group G] [Fintype G] (a : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G :=
  ∑ g, MonoidAlgebra.single g⁻¹ (star (a.coeff g))

open Classical in
/-- The comultiplication of `C(G)`: `Δf = ∑ f(xy) δₓ ⊗ δ_y`, that is `Δf(x,y) = f(xy)`. -/
noncomputable def comulFun (G : Type) [Group G] [Fintype G] : (G → ℂ) →ₗ[ℂ] (G → ℂ) ⊗[ℂ] (G → ℂ) where
  toFun f := ∑ x, ∑ y, f (x * y) • (Pi.single x (1 : ℂ) ⊗ₜ[ℂ] Pi.single y (1 : ℂ))
  map_add' f g := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply]

/-- The antipode of `C(G)`. -/
def antipodeFun {G : Type} [Group G] (f : G → ℂ) : G → ℂ := fun x => f x⁻¹

theorem main :
    (∀ (G : Type) [Group G] [Fintype G] (p : ℕ), p.Prime → p ∣ Module.finrank ℂ (MonoidAlgebra ℂ G) →
      (∃ B : Subalgebra ℂ (MonoidAlgebra ℂ G),
        IsHopfStar (A := MonoidAlgebra ℂ G) Coalgebra.comul (HopfAlgebra.antipode ℂ (A := MonoidAlgebra ℂ G)) starCG B ∧ Module.finrank ℂ B = p) ∧
      HasRatio (A := MonoidAlgebra ℂ G) Coalgebra.comul starCG p) ∧
    (∀ (G : Type) [Group G] [Fintype G] (p : ℕ), p.Prime → p ∣ Module.finrank ℂ (G → ℂ) →
      HasRatio (comulFun G) star p) ∧
    (∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G] (B : Subalgebra ℂ (G → ℂ)),
      IsHopfStar (comulFun G) antipodeFun star B ↔ B = ⊥ ∨ B = ⊤) ∧
    (2 * 3 * 5 ∣ Module.finrank ℂ (alternatingGroup (Fin 5) → ℂ) ∧
      ∀ B : Subalgebra ℂ (alternatingGroup (Fin 5) → ℂ),
        IsHopfStar (comulFun (alternatingGroup (Fin 5))) antipodeFun star B → ¬ (Module.finrank ℂ B).Prime) := by sorry

end OMA.S_mo_219613_c2
