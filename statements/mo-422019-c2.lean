-- corrects: mo-422019
import Mathlib

/-!
# Two incomparable classes of weak equivalences

Josh Lackman, https://mathoverflow.net/questions/422019

The double category suggested in the discussion is G. Horel's D(C,H,V),
*Operads, modules and topological field theories*, §2.3, p. 11
(https://geoffroy.horel.org/Operads%2C%20modules%20and%20TFT.pdf#page=11).
Horel allows arbitrary wide subcategories. Here each direction additionally
satisfies two-out-of-six. We check the square construction and then combine
the directions by finite two-out-of-six derivations. This latter closure
is a separate construction, not an assertion attributed to Horel.
-/

namespace OMA.S_mo_422019_c2

open CategoryTheory

variable {C : Type 1} [Category.{0} C]

def IsHomotopical (W : MorphismProperty C) : Prop :=
  (∀ X : C, W (𝟙 X)) ∧ ∀ {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E),
    W (f ≫ g) → W (g ≫ h) → W f ∧ W g ∧ W h ∧ W (f ≫ g ≫ h)

def Wide (W : MorphismProperty C) : Prop :=
  (∀ X : C, W (𝟙 X)) ∧ ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
    W f → W g → W (f ≫ g)

/-- Squares of D(C,H,V), with boundary in top, bottom, left, right order.
For a fixed boundary squares are propositions, so all parallel pastings
(in particular both sides of interchange) agree by proof irrelevance. -/
def Square (H V : MorphismProperty C) {A B D E : C}
    (t : A ⟶ B) (b : D ⟶ E) (l : A ⟶ D) (r : B ⟶ E) : Prop :=
  H t ∧ H b ∧ V l ∧ V r ∧ t ≫ r = l ≫ b

def HorelDouble (H V : MorphismProperty C) : Prop :=
  Wide H ∧ Wide V ∧
  (∀ {A B : C} (f : A ⟶ B), Square H V f f (𝟙 A) (𝟙 B) ↔ H f) ∧
  (∀ {A B : C} (f : A ⟶ B), Square H V (𝟙 A) (𝟙 B) f f ↔ V f) ∧
  (∀ {A B D E F G : C} {t : A ⟶ B} {u : B ⟶ D} {b : E ⟶ F} {c : F ⟶ G}
      {l : A ⟶ E} {m : B ⟶ F} {r : D ⟶ G},
    Square H V t b l m → Square H V u c m r → Square H V (t ≫ u) (b ≫ c) l r) ∧
  (∀ {A B D E F G : C} {t : A ⟶ B} {m : D ⟶ E} {b : F ⟶ G}
      {l : A ⟶ D} {r : B ⟶ E} {s : D ⟶ F} {q : E ⟶ G},
    Square H V t m l r → Square H V m b s q → Square H V t b (l ≫ s) (r ≫ q))

/-- Each step adds one of the four conclusions of two-out-of-six. -/
inductive Generated (H V : MorphismProperty C) : {A B : C} → (A ⟶ B) → Prop
  | edge {A B : C} {f : A ⟶ B} : H f ∨ V f → Generated H V f
  | first {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E)
      (p : Generated H V (f ≫ g)) (q : Generated H V (g ≫ h)) :
      Generated H V f
  | middle {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E)
      (p : Generated H V (f ≫ g)) (q : Generated H V (g ≫ h)) :
      Generated H V g
  | last {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E)
      (p : Generated H V (f ≫ g)) (q : Generated H V (g ≫ h)) :
      Generated H V h
  | triple {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E)
      (p : Generated H V (f ≫ g)) (q : Generated H V (g ≫ h)) :
      Generated H V (f ≫ g ≫ h)

theorem main : ∀ {C : Type 1} [Category.{0} C] (H V : MorphismProperty C),
    ¬ H ≤ V → ¬ V ≤ H → IsHomotopical H → IsHomotopical V →
    HorelDouble H V ∧
    ∃ W : MorphismProperty C, (∀ {A B : C} (f : A ⟶ B), W f ↔ Generated H V f) ∧
      IsHomotopical W ∧ H < W ∧ V < W ∧
      (∀ U : MorphismProperty C, IsHomotopical U → H ≤ U → V ≤ U → W ≤ U) := by
  sorry

end OMA.S_mo_422019_c2
