-- corrects: mo-389030
import Mathlib

/-!
MathOverflow 389030. Since target charts point out of Y, decoding uses
their inverses. We write the equivalent forward equations on each chart.
The same F indexes target charts and gives the reconstructed values.

The finite tests need no coherent choices across different samples.
If the diagonal equations have finite fibers, the tests use all candidates.
For infinite fibers the general criterion allows finite lists fixed before
testing. On the real line with identity source charts and target charts
z ↦ z - y, a three-point test removes even the lists.
-/
namespace OMA.S_mo_389030_c2

def Fits {X Y : Type} (R : X → X → Y → Y → Prop) (K : X → Set Y) : Prop :=
  ∀ s : Finset X, ∃ g : (x : ↥s) → ↥(K x.val),
    ∀ x t : ↥s, R x.val t.val (g x).val (g t).val

def Translates (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, Continuous F ∧ ∀ x t, F t - F x = f x t

theorem main :
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n m : ℕ)
      (φ : X → OpenPartialHomeomorph X (Fin n → ℝ))
      (ψ : Y → OpenPartialHomeomorph Y (Fin m → ℝ))
      (_ : ∀ x, x ∈ (φ x).source) (_ : ∀ y, y ∈ (ψ y).source)
      (f : X → (Fin n → ℝ) → (Fin m → ℝ))
      (_ : ∀ x, ContinuousOn (f x) (φ x).target),
      let R := fun (x t : X) (y z : Y) => t ∈ (φ x).source →
        z ∈ (ψ y).source ∧ ψ y z = f x (φ x t)
      let D := fun x => {y : Y | ψ y y = f x (φ x x)}
      let G := ∃ F : X → Y, Continuous F ∧ ∀ x t, R x t (F x) (F t)
      (G ↔ ∃ K : X → Set Y, (∀ x, (K x).Finite ∧ K x ⊆ D x) ∧ Fits R K) ∧
      ((∀ x, (D x).Finite) → (G ↔ Fits R D))) ∧
    (∀ f : ℝ → ℝ → ℝ, (∀ x, Continuous (f x)) →
      (Translates f ↔ ∀ x t u, f x t + f t u = f x u)) ∧
    ((∀ x : ℝ, ContDiff ℝ ⊤ (fun t : ℝ => (t - x)^2)) ∧
      (∀ x : ℝ, (x - x)^2 = 0) ∧ ¬ Translates (fun x t => (t - x)^2)) ∧
    (Translates (fun x t => t - x) ∧
      ∃ x y t : ℝ, t - x ≠ t - y) := by sorry

end OMA.S_mo_389030_c2
