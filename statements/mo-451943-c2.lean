-- corrects: mo-451943
import Mathlib

/-!
The monochromatic principle and the axiom of choice, https://mathoverflow.net/questions/451943
Credit: @pankajarm
For a single infinite set `A`, `main` proves that the conclusion of (Non-Mono) holds for `A` exactly when `A` is
Dedekind-infinite, i.e. in bijection with a proper subset of itself. Consequence for the question: the short argument for
the direction from Non-Mono to Dedekind-infinite (if `A` is its only equipotent subset then `A` itself is always
monochromatic) uses no choice, so on paper (Non-Mono) implies in ZF that every infinite set is Dedekind-infinite.
The second part isolates where choice enters the converse: any function `r` choosing one representative in every class of
subsets of `A` modulo finite symmetric difference gives an explicit colouring, by the parity of the size of `B ∆ r B`.
This is a partial answer: whether (Non-Mono) implies the axiom of choice, the partition principle or the dual
Cantor-Bernstein theorem is not settled, and Lean's logic is classical, so provability in ZF is a remark here and is not
part of the formal statement.
-/

namespace OMA.S_mo_451943_c2

/-- `[A]^A`: the subsets of `A` in bijection with `A`. -/
def Big {α : Type} (A : Set α) : Set (Set α) := {B | B ⊆ A ∧ Nonempty (B ≃ A)}

/-- `B` is monochromatic for `S`: `P(B) ∩ S = ∅`, or `P(B) ∩ [A]^A ⊆ S`. -/
def Mono {α : Type} (A : Set α) (S : Set (Set α)) (B : Set α) : Prop :=
  𝒫 B ∩ S = ∅ ∨ 𝒫 B ∩ Big A ⊆ S

/-- `S ⊆ [A]^A` has no monochromatic `B ∈ [A]^A`. -/
def Witness {α : Type} (A : Set α) (S : Set (Set α)) : Prop :=
  S ⊆ Big A ∧ ∀ B ∈ Big A, ¬ Mono A S B

/-- `A` is in bijection with a proper subset of itself. -/
def DedekindInfinite {α : Type} (A : Set α) : Prop := ∃ B, B ⊂ A ∧ Nonempty (B ≃ A)

/-- The colouring given by a choice `r` of representatives modulo finite sets. -/
def parityColouring {α : Type} (A : Set α) (r : Set α → Set α) : Set (Set α) :=
  {B | B ∈ Big A ∧ Even (symmDiff B (r B)).ncard}

theorem main :
    (∀ (α : Type) (A : Set α), (∃ S, Witness A S) ↔ DedekindInfinite A) ∧
    (∀ (α : Type) (A : Set α) (r : Set α → Set α), DedekindInfinite A →
      (∀ B, (symmDiff B (r B)).Finite) →
      (∀ B C, (symmDiff B C).Finite → r B = r C) →
      Witness A (parityColouring A r)) := by sorry

end OMA.S_mo_451943_c2
