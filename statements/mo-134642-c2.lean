-- corrects: mo-134642
import Mathlib

/-!
MathOverflow 134642. Interpret the two-sided limit as an inverse limit in
the arrow category of endofunctors over intervals [-l,r] ordered by inclusion.
Allow any transition squares and even discard an arbitrary initial region
by working above a base interval. The question is whether the adjunction
data alone always suffice for this interpretation.
-/
namespace OMA.S_mo_134642_c2
open CategoryTheory CategoryTheory.Limits Opposite
variable {A : Type} [Category.{0} A]

noncomputable def segment (a : ℤ → Arrow (A ⥤ A)) (i : ℤ) : ℕ → Arrow (A ⥤ A)
  | 0 => a i
  | n+1 => Arrow.mk (NatTrans.hcomp (segment a i n).hom (a (i+n+1)).hom)

noncomputable def window (a : ℤ → Arrow (A ⥤ A)) (l r : ℕ) :=
  segment a (-(l : ℤ)) (l+r)

theorem main :
    ∀ {C : Type} [Category.{0} C] (F G : ℤ → (C ⥤ C))
      (f : ∀ i, F i ⊣ F (i+1)) (g : ∀ i, G i ⊣ G (i+1))
      (η₀ : F 0 ⟶ G 0),
    ∃ (e : ∀ k : ℤ, F (2*k) ⟶ G (2*k))
      (o : ∀ k : ℤ, G (2*k+1) ⟶ F (2*k+1)),
      e 0 = η₀ ∧
      (∀ k, o k = conjugateEquiv (g (2*k)) (f (2*k)) (e k)) ∧
      (∀ k, e (k+1) =
        eqToHom (congrArg F (show 2*(k+1) = 2*k+1+1 by omega)) ≫
        conjugateEquiv (f (2*k+1)) (g (2*k+1)) (o k) ≫
        eqToHom (congrArg G (show 2*k+1+1 = 2*(k+1) by omega))) ∧
      let a := fun i : ℤ => if i % 2 = 0 then Arrow.mk (e (i/2)) else Arrow.mk (o (i/2))
      ∃ (l r : ℕ) (D : (ℕ × ℕ)ᵒᵖ ⥤ Arrow (C ⥤ C)),
        (∀ p : ℕ × ℕ, Nonempty (D.obj (op p) ≅ window a (l+p.1) (r+p.2))) ∧
        HasLimit D := by sorry

end OMA.S_mo_134642_c2
