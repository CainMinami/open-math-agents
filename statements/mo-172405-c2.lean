-- corrects: mo-172405
import Mathlib

/-!
# Subsets of a group as an algebraic structure
https://mathoverflow.net/questions/172405

An injective operation-preserving map identifies the ef structure with its range.
The criterion below uses only the operation tables and formal word reduction.
Guess which ordered pairs have a witness in the first set outside the second.
Starting with one letter per guessed pair, close under products, inverses and
splitting a word labelled x*y into a fresh left letter and the forced remainder.
No witness may acquire its excluded label, and each distinct pair needs a direction.
-/
open scoped Pointwise
namespace OMA.S_mo_172405_c2

inductive Term (F : Type) where
  | seed (x y : F)
  | prod (s t : Term F)
  | rev (t : Term F)
  | left (x y : F) (t : Term F)

variable {F : Type}

def word : Term F → FreeGroup (Term F)
  | .prod s t => word s * word t
  | .rev t => (word t)⁻¹
  | .seed x y => FreeGroup.of (.seed x y)
  | .left x y t => FreeGroup.of (.left x y t)

variable [Semigroup F] [Inv F]

inductive Label (D : F → F → Prop) : F → Term F → Prop where
  | start {x y} : D x y → Label D x (.seed x y)
  | mul {x y s t} : Label D x s → Label D y t → Label D (x*y) (.prod s t)
  | inv {x s} : Label D x s → Label D x⁻¹ (.rev s)
  | fst {x y t} : Label D (x*y) t → Label D x (.left x y t)
  | snd {x y t} : Label D (x*y) t → Label D y (.prod (.rev (.left x y t)) t)
  | eq {x s t} : Label D x s → word s = word t → Label D x t

theorem main : ∀ (A : Type) [Semigroup A] [Inv A],
    (∀ x : A, (x⁻¹)⁻¹ = x) → (∀ x y : A, (x*y)⁻¹ = y⁻¹*x⁻¹) →
    ((∃ (G : Type) (inst : Group G) (f : A → Set G), Function.Injective f ∧
      (∀ x y, f (x*y) = f x * f y) ∧ (∀ x, f x⁻¹ = (f x)⁻¹)) ↔
    ∃ D : A → A → Prop, (∀ x y, x ≠ y → D x y ∨ D y x) ∧
      ∀ x y, D x y → ¬ Label D y (.seed x y)) := by sorry

end OMA.S_mo_172405_c2
