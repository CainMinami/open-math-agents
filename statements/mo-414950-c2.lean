-- corrects: mo-414950
import Mathlib

/-!
Universal property of dg-algebras, https://mathoverflow.net/questions/414950
Credit: @pankajarm
Tim Campion's comment says that simplicial commutative rings over k are obtained by universally
adjoining homotopy sifted colimits to the free objects, which suggests looking at algebras only
through maps from free ones. `main` proves the full faithfulness behind this, for associative
algebras over a field k, with T n the free algebra on n generators:
(1) maps T n -> A form a presheaf on free algebras that sends coproducts to products: a map
T (m+n) -> A is exactly a pair of maps T m -> A, T n -> A;
(2) for algebras A, B every family Hom(T n, A) -> Hom(T n, B) natural in T n comes from a unique
algebra map A -> B;
(3) the same for simplicial algebras (the model of connective dg-algebras named in Jon Pridham's
comment), with families natural in T n and in the simplicial degree.
This is a partial answer, in ordinary categories: the essential image, the localization at weak
equivalences and the comparison with dg-algebras are not covered.
-/

namespace OMA.S_mo_414950_c2

open CategoryTheory

/-- The free associative `k`-algebra on `n` generators. -/
abbrev T (k : Type) [Field k] (n : ℕ) : Type := FreeAlgebra k (Fin n)

/-- The map of free algebras induced by a map of the generators. -/
noncomputable def onGens (k : Type) [Field k] {m n : ℕ} (e : Fin m → Fin n) : T k m →ₐ[k] T k n :=
  FreeAlgebra.lift k fun i => FreeAlgebra.ι k (e i)

theorem main : ∀ (k : Type) [Field k],
    (∀ (A : Type) [Ring A] [Algebra k A] (m n : ℕ) (x : T k m →ₐ[k] A) (y : T k n →ₐ[k] A),
      ∃! z : T k (m + n) →ₐ[k] A,
        z.comp (onGens k (Fin.castAdd n)) = x ∧ z.comp (onGens k (Fin.natAdd m)) = y) ∧
    (∀ (A B : Type) [Ring A] [Algebra k A] [Ring B] [Algebra k B]
      (φ : ∀ n, (T k n →ₐ[k] A) → (T k n →ₐ[k] B)),
      (∀ (m n : ℕ) (u : T k m →ₐ[k] T k n) (x : T k n →ₐ[k] A),
        φ m (x.comp u) = (φ n x).comp u) →
      ∃! f : A →ₐ[k] B, ∀ n x, φ n x = f.comp x) ∧
    (∀ (S S' : SimplexCategoryᵒᵖ ⥤ AlgCat.{0} k)
      (φ : ∀ d n, (T k n →ₐ[k] S.obj d) → (T k n →ₐ[k] S'.obj d)),
      (∀ d (m n : ℕ) (u : T k m →ₐ[k] T k n) (x : T k n →ₐ[k] S.obj d),
        φ d m (x.comp u) = (φ d n x).comp u) →
      (∀ (d e : SimplexCategoryᵒᵖ) (θ : d ⟶ e) (n : ℕ) (x : T k n →ₐ[k] S.obj d),
        φ e n ((S.map θ).hom.comp x) = (S'.map θ).hom.comp (φ d n x)) →
      ∃! η : S ⟶ S', ∀ d n x, φ d n x = (η.app d).hom.comp x) := by sorry

end OMA.S_mo_414950_c2
