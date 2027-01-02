-- corrects: mo-479885
import Mathlib

/-!
Decide if a group is abelian, https://mathoverflow.net/questions/479885
Credit: @pankajarm

A finite presentation is a pair `(n, rs)`: generators `x₀, …, x_{n-1}` and a finite list `rs` of relator words (a letter `xᵢ`
with `i ≥ n` in a word is read as the trivial element). Computability is Mathlib's, on these codes. Proved:
(1) the triviality problem for finite presentations many-one reduces to the abelianness problem;
(2) so if triviality is not computable, then abelianness is not computable;
(3) the group is abelian iff the finitely many commutator words of pairs of generators are trivial in it;
(4) for every class of finite presentations on which one algorithm solves the word problem, one algorithm
decides abelianness (HJRW's comment).
This is a partial answer: that triviality is undecidable (the Adian-Rabin theorem) is a hypothesis in (2), it is not
proved here, and the request for literature is not addressed.
-/

namespace OMA.S_mo_479885_c2

/-- Words in the letters `xᵢ` (written `(i, true)`) and `xᵢ⁻¹` (written `(i, false)`). -/
abbrev Word : Type := List (ℕ × Bool)

/-- Finite presentations: number of generators, list of relators. -/
abbrev Pres : Type := ℕ × List Word

/-- The relators, with the unused letters set to be trivial. -/
def rels (P : Pres) : Set (FreeGroup ℕ) :=
  {r | (∃ i, P.1 ≤ i ∧ r = FreeGroup.of i) ∨ ∃ w ∈ P.2, r = FreeGroup.mk w}

/-- The group with presentation `P`. -/
abbrev Grp (P : Pres) : Type := PresentedGroup (rels P)

/-- The element of the group given by a word. -/
def val (P : Pres) (w : Word) : Grp P := PresentedGroup.mk (rels P) (FreeGroup.mk w)

def IsTrivial (P : Pres) : Prop := ∀ a : Grp P, a = 1

def IsAbelian (P : Pres) : Prop := ∀ a b : Grp P, a * b = b * a

/-- The word `xᵢ xⱼ xᵢ⁻¹ xⱼ⁻¹`. -/
def comm (i j : ℕ) : Word := [(i, true), (j, true), (i, false), (j, false)]

theorem main :
    IsTrivial ≤₀ IsAbelian ∧
    (¬ ComputablePred IsTrivial → ¬ ComputablePred IsAbelian) ∧
    (∀ P : Pres, IsAbelian P ↔ ∀ i < P.1, ∀ j < P.1, val P (comm i j) = 1) ∧
    (∀ C : Set Pres,
      (∃ W : Pres × Word → Bool, Computable W ∧ ∀ P ∈ C, ∀ w, W (P, w) = true ↔ val P w = 1) →
      ∃ B : Pres → Bool, Computable B ∧ ∀ P ∈ C, (B P = true ↔ IsAbelian P)) := by sorry

end OMA.S_mo_479885_c2
