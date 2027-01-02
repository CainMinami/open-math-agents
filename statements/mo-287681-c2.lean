-- corrects: mo-287681
import Mathlib

/-!
MathOverflow 287681. A sufficient weakening in several variables is a finite
holomorphic covering. We also give a criterion for general test classes using
products along the fibers and exhibit a genuine two-sheeted example.
-/
namespace OMA.S_mo_287681_c2
open Set Filter Topology

abbrev Space (n : ℕ) := Fin n → ℂ

variable {n d : ℕ}

def hull (D : Set (Space n)) (F : Set (Space n → ℂ)) (K : Set (Space n)) : Set (Space n) :=
  {x | x ∈ D ∧ ∀ g ∈ F, ∀ r : ℝ, (∀ w ∈ K, ‖g w‖ ≤ r) → ‖g x‖ ≤ r}

def convexFor (D : Set (Space n)) (F : Set (Space n → ℂ)) : Prop :=
  ∀ K ⊆ D, IsCompact K → IsCompact (hull D F K)

def holDomain (D : Set (Space n)) : Prop :=
  IsOpen D ∧ IsConnected D ∧ convexFor D {g | DifferentiableOn ℂ g D}

/-- The labels of the points over each y need not vary continuously. -/
def listsFibers (D : Set (Space n)) (f : Space n → Space n)
    (s : Fin d → Space n → Space n) : Prop :=
  ∀ y ∈ f '' D, ∀ x, (x ∈ D ∧ f x = y) ↔ ∃ i, s i y = x

/-- Around each image point the sheets can be relabeled holomorphically. -/
def finiteCover (D : Set (Space n)) (f : Space n → Space n) (d : ℕ) : Prop :=
  DifferentiableOn ℂ f D ∧ ∃ s : Fin d → Space n → Space n, listsFibers D f s ∧
    ∀ y ∈ f '' D, Function.Injective (fun i => s i y) ∧
      ∃ U ∈ 𝓝 y, U ⊆ f '' D ∧ ∃ b : Fin d → Space n → Space n,
        (∀ i, DifferentiableOn ℂ (b i) U) ∧
        ∀ z ∈ U, ∃ σ : Equiv.Perm (Fin d), ∀ i, b i z = s (σ i) z

theorem main :
    (∀ (n d : ℕ) (D : Set (Space n)) (f : Space n → Space n),
      holDomain D → finiteCover D f d → holDomain (f '' D)) ∧
    (∃ (D : Set (Space 2)) (f : Space 2 → Space 2),
      D ≠ univ ∧ holDomain D ∧ finiteCover D f 2 ∧ ¬ InjOn f D ∧ holDomain (f '' D)) ∧
    (∀ (n d : ℕ) (D : Set (Space n)) (f : Space n → Space n)
       (s : Fin d → Space n → Space n) (F G : Set (Space n → ℂ)),
      ContinuousOn f D → listsFibers D f s →
      (∀ K ⊆ f '' D, IsCompact K → IsCompact (D ∩ f ⁻¹' K)) →
      (∀ g ∈ G, ContinuousOn g (f '' D)) →
      (∀ g ∈ F, ∀ c : ℂ, ∀ m : ℕ,
        (fun y => 1 - ∏ i, (1 - (c * g (s i y)) ^ m)) ∈ G) →
      convexFor D F → convexFor (f '' D) G) := by sorry

end OMA.S_mo_287681_c2
