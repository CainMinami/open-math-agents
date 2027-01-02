-- corrects: mo-346179
import Mathlib

/-!
Deligne's internal characterisation of Tannakian categories - glueing of algebras,
https://mathoverflow.net/questions/346179
Credit: @pankajarm

This is a partial answer: it proves the finite glueing step in an abstract symmetric monoidal
preadditive category `C` with finite biproducts (tensor additive in each variable). Given
commutative monoid objects `A`, `A'` and objects `X`, `Y` with `X ⊗ A ≅ A^{⊕d}` and
`Y ⊗ A' ≅ A'^{⊕e}`, the object `B = A ⊗ A'` is a commutative monoid, the maps `A → B`,
`A' → B` are monoid maps, and `X ⊗ B ≅ B^{⊕d}`, `Y ⊗ B ≅ B^{⊕e}`. Iterating gives any finite
family; the isomorphisms are of objects only (compatibility with the `B`-module structure is not
checked), and the colimit over all `X`, and `B ≠ 0`, are not covered. The idea (tensor products
instead of the direct sum) is the one in the comment on the question and in Deligne's proof.
-/

open CategoryTheory MonoidalCategory Limits MonObj

namespace OMA.S_mo_346179_c2

theorem main :
    ∀ (C : Type) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
      [MonoidalPreadditive C] [HasFiniteBiproducts C]
      (A A' X Y : C) [MonObj A] [IsCommMonObj A] [MonObj A'] [IsCommMonObj A'] (d e : ℕ),
      (X ⊗ A ≅ ⨁ fun _ : Fin d => A) → (Y ⊗ A' ≅ ⨁ fun _ : Fin e => A') →
      Nonempty (IsCommMonObj (A ⊗ A')) ∧
      IsMonHom ((ρ_ A).inv ≫ (A ◁ η[A'])) ∧
      IsMonHom ((λ_ A').inv ≫ (η[A] ▷ A')) ∧
      Nonempty (X ⊗ (A ⊗ A') ≅ ⨁ fun _ : Fin d => A ⊗ A') ∧
      Nonempty (Y ⊗ (A ⊗ A') ≅ ⨁ fun _ : Fin e => A ⊗ A') := by sorry

end OMA.S_mo_346179_c2
