-- corrects: mo-234567
import Mathlib

/-!
MathOverflow 234567. A compatible system is encoded by a functor on labelled
opens. Its maps include restrictions from a later open to its trace on an
earlier stage. Functoriality gives naturality and coherence of these maps.
The gluing test below only compares sections within one stage.
-/
namespace OMA.S_mo_234567_c2
open CategoryTheory Opposite
variable {X : Type} [TopologicalSpace X] {k : ℕ}

structure Patch (D : Fin (k+1) → Set X) where
  stage : Fin (k+1)
  carrier : Set X
  relOpen : ∃ O : Set X, IsOpen O ∧ carrier = D stage ∩ O

variable {D : Fin (k+1) → Set X}

instance : Preorder (Patch D) where
  le A B := A.stage ≤ B.stage ∧ A.carrier ⊆ B.carrier
  le_refl _ := ⟨le_rfl, Set.Subset.rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.trans g.2⟩

def Covers (A : Patch D) (R : Presieve A) : Prop :=
  ∀ x ∈ A.carrier, ∃ (B : Patch D) (f : B ⟶ A), B.stage = A.stage ∧ x ∈ B.carrier ∧ R f

def Stagewise (P : (Patch D)ᵒᵖ ⥤ Type) : Prop :=
  ∀ (A : Patch D) (R : Presieve A),
    (∀ ⦃B⦄ (f : B ⟶ A), R f → B.stage = A.stage) → Covers A R →
    ∀ x : R.FamilyOfElements P,
      (∀ ⦃B C W : Patch D⦄ (u : W ⟶ B) (v : W ⟶ C) ⦃f : B ⟶ A⦄ ⦃g : C ⟶ A⦄
        (hf : R f) (hg : R g), W.stage = A.stage →
          P.map u.op (x f hf) = P.map v.op (x g hg)) →
      ∃! t, x.IsAmalgamation t

/-- Each stage open is a trace of an open at the full stage.
The combined sheaf has exactly the gluing laws of the individual stages. -/
theorem main : ∀ (D : Fin (k+1) → Set X), Monotone D → D (Fin.last k) = Set.univ →
    (∀ U : Set X, IsOpen U ↔ ∃ A : Patch D, A.stage = Fin.last k ∧ A.carrier = U) ∧
    (∀ A : Patch D, ∃ U : Patch D, U.stage = Fin.last k ∧ IsOpen U.carrier ∧
      A ≤ U ∧ A.carrier = D A.stage ∩ U.carrier) ∧
    ∃ J : GrothendieckTopology (Patch D),
      (∀ A (S : Sieve A), S ∈ J A ↔ Covers A S.arrows) ∧
      ∀ F : (Patch D)ᵒᵖ ⥤ AddCommGrpCat.{0},
        Presheaf.IsSheaf J F ↔ Stagewise (F ⋙ forget AddCommGrpCat) := by sorry
end OMA.S_mo_234567_c2
