-- corrects: mo-344653
import Mathlib

/-!
Source on smooth equivalence relations under continuous reducibility?, https://mathoverflow.net/questions/344653
Credit: @pankajarm
Background result on the structure the question asks about; it gives no literature source and no classification.
`main` proves three facts. (1) A relation on any topological space reduces continuously to equality on Cantor space iff
countably many clopen sets separate its classes. (2) For relations with the two classes `A` and its complement,
continuous reducibility is Wadge reducibility of `A` to `B` or of the complement of `A` to `B`. (3) On Baire space the
two-class relations of `{x | x 0 = 0}`, `{0}` and `{x | x is eventually 0}` are all Borel reducible to each other, but
they form a strictly increasing chain under continuous reducibility. So continuous reducibility is strictly finer than
the count of classes. The Brownian motion suggestion in the first answer is not covered.
-/

namespace OMA.S_mo_344653_c2

/-- `E` is reducible to `F` by a continuous map. -/
def ContRed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, Continuous f ∧ ∀ x y, E x y ↔ F (f x) (f y)

/-- `E` is reducible to `F` by a Borel map. -/
def BorelRed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, @Measurable X Y (borel X) (borel Y) f ∧ ∀ x y, E x y ↔ F (f x) (f y)

/-- The equivalence relation whose classes are `A` and its complement. -/
def twoClass {X : Type} (A : Set X) (x y : X) : Prop := x ∈ A ↔ y ∈ A

/-- Three subsets of Baire space: a clopen set, a point, and the eventually zero sequences. -/
def level : Fin 3 → Set (ℕ → ℕ) :=
  ![{x | x 0 = 0}, {x | ∀ n, x n = 0}, {x | ∃ N, ∀ n ≥ N, x n = 0}]

theorem main :
    (∀ (X : Type) [TopologicalSpace X] (E : X → X → Prop),
      ContRed E (fun a b : ℕ → Bool => a = b) ↔
        ∃ U : ℕ → Set X, (∀ n, IsClopen (U n)) ∧ ∀ x y, E x y ↔ ∀ n, (x ∈ U n ↔ y ∈ U n)) ∧
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y),
      ContRed (twoClass A) (twoClass B) ↔
        ∃ f : X → Y, Continuous f ∧ (f ⁻¹' B = A ∨ f ⁻¹' B = Aᶜ)) ∧
    (∀ i j : Fin 3, BorelRed (twoClass (level i)) (twoClass (level j)) ∧
      (ContRed (twoClass (level i)) (twoClass (level j)) ↔ i ≤ j)) := by sorry

end OMA.S_mo_344653_c2
