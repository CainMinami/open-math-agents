-- corrects: mo-183054
import Mathlib

/-!
MathOverflow 183054, lifting formulation from the postscript.
For arbitrary classes in a preadditive category we test the maps induced by
postcomposition on the cokernel and kernel of precomposition. The tests
below use representatives, so no categorical kernels or cokernels are needed.
-/
namespace OMA.S_mo_183054_c2

open CategoryTheory

variable {C : Type 1} [Category.{0} C] {A B X Y : C}

def Weak (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  ∀ (u : A ⟶ X) (v : B ⟶ Y), u ≫ p = i ≫ v →
    ∃ d : B ⟶ X, i ≫ d = u ∧ d ≫ p = v

def Strong (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  ∀ (u : A ⟶ X) (v : B ⟶ Y), u ≫ p = i ≫ v →
    ∃! d : B ⟶ X, i ≫ d = u ∧ d ≫ p = v

def Extends (i : A ⟶ B) (u : A ⟶ X) : Prop :=
  ∃ t : B ⟶ X, i ≫ t = u

variable [Preadditive C]

/-- Injectivity on the cokernel of precomposition by i. -/
def ReflectsExtension (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  ∀ u : A ⟶ X, Extends i (u ≫ p) → Extends i u

/-- Surjectivity on the kernel of precomposition by i. -/
def OntoKernel (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  ∀ v : B ⟶ Y, i ≫ v = 0 → ∃ t : B ⟶ X, i ≫ t = 0 ∧ t ≫ p = v

/-- The common kernel controlling differences of fillers is zero. -/
def Rigid (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  ∀ t : B ⟶ X, i ≫ t = 0 → t ≫ p = 0 → t = 0

/-- A criterion for strong lifting forward and strictly weak lifting backward. -/
theorem main :
    ∀ (D : Type 1) [Category.{0} D] [Preadditive D] (E M : MorphismProperty D),
    ((∀ ⦃A B X Y : D⦄ (e : A ⟶ B) (m : X ⟶ Y), E e → M m →
        Strong e m ∧ Weak m e) ∧
      ¬ (∀ ⦃A B X Y : D⦄ (e : A ⟶ B) (m : X ⟶ Y), E e → M m → Strong m e)) ↔
    ((∀ ⦃A B X Y : D⦄ (e : A ⟶ B) (m : X ⟶ Y), E e → M m →
        ReflectsExtension e m ∧ OntoKernel e m ∧ Rigid e m ∧
        ReflectsExtension m e ∧ OntoKernel m e) ∧
      ∃ (A B X Y : D) (e : A ⟶ B) (m : X ⟶ Y), E e ∧ M m ∧
        ∃ t : Y ⟶ A, m ≫ t = 0 ∧ t ≫ e = 0 ∧ t ≠ 0) := by sorry

end OMA.S_mo_183054_c2
