import OMAStatements.S_arxiv_2012_09787
import Mathlib

/-!
# Reduction arxiv-2012.09787.R1: Diophantine definitions of ℤ

H1 is the standard transfer step: in a ring of characteristic zero, a Diophantine definition of
the image of `ℤ` gives an interpretation of `(ℤ, +, *)` with `r = 1`, equality as the equivalence
relation, and the ring operations as the graph relations. H2 is the case `K = ℚ` up to
isomorphism: when `[K : ℚ] = 1`, every algebraic integer of `K` is a rational integer, so the image
of `ℤ` is all of `𝓞 K`. H3 is the open case: `ℤ` is a Diophantine subset of `𝓞 K` for every
number field of degree different from one (the Denef-Lipshitz conjecture).
-/

namespace OMA.R_arxiv_2012_09787_R1

open OMA.S_arxiv_2012_09787

/-- A Diophantine definition of the image of `ℤ` gives an interpretation of `ℤ`. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [CharZero R],
    IsDiophantineSet R 1 (fun x => ∃ z : ℤ, x 0 = (z : R)) → IsDiophantineInterpretableInt R

/-- Degree one: `ℤ` is Diophantine in `𝓞 K` when `K` has degree one over `ℚ`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 1 →
    IsDiophantineSet (NumberField.RingOfIntegers K) 1
      (fun x => ∃ z : ℤ, x 0 = (z : NumberField.RingOfIntegers K))

/-- The open case: `ℤ` is Diophantine in `𝓞 K` for every other number field. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≠ 1 →
    IsDiophantineSet (NumberField.RingOfIntegers K) 1
      (fun x => ∃ z : ℤ, x 0 = (z : NumberField.RingOfIntegers K))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2012_09787.main := by
  intro h1 h2 h3 K _ _
  apply h1
  by_cases hK : Module.finrank ℚ K = 1
  · exact h2 K hK
  · exact h3 K hK

end OMA.R_arxiv_2012_09787_R1
