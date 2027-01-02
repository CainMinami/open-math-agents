-- corrects: oeis-a396884
import Mathlib.Init

/-!
Smallest polyiamond containers, https://oeis.org/A396884
Credit: @pankajarm
Partial answer for Peter Exley's n = 2 case. Use triples with sum 0 or 1
for triangular cells. Adjacent pairs differ by a coordinate unit. Translations
of sum zero and two coordinate swaps suffice to fit every such pair into
one fixed dimer. Even allowing any injective placements, a container needs
at least two cells. For the generated symmetry group every size-two solution
is a copy of that dimer. No higher terms are claimed.
-/

namespace OMA.S_oeis_a396884_c2

abbrev Cell := Int × Int × Int

def dimer (p q : Cell) : Prop :=
  p.1 + p.2.1 + p.2.2 = 0 ∧
    (q = (p.1+1,p.2.1,p.2.2) ∨ q = (p.1,p.2.1+1,p.2.2) ∨
     q = (p.1,p.2.1,p.2.2+1))

inductive Move : (Cell → Cell) → Prop
  | shift (a b c : Int) (h : a+b+c = 0) :
    Move (fun p => (p.1+a,p.2.1+b,p.2.2+c))
  | swapY : Move (fun p => (p.2.1,p.1,p.2.2))
  | swapZ : Move (fun p => (p.2.2,p.2.1,p.1))
  | comp {f g} : Move f → Move g → Move (fun p => f (g p))

def covers (R : (Cell → Cell) → Prop) (C : List Cell) : Prop :=
  ∀ p q, dimer p q → ∃ f, R f ∧ f p ∈ C ∧ f q ∈ C

def base : Cell := (0,0,0)
def tip : Cell := (1,0,0)

theorem main : dimer base tip ∧ covers Move [base,tip] ∧
    (∀ (R : (Cell → Cell) → Prop) (C : List Cell),
      (∀ f, R f → ∀ p q, f p = f q → p = q) → covers R C → 2 ≤ C.length) ∧
    (∀ C, covers Move C → C.length = 2 →
      ∃ f, Move f ∧ ∀ p, p ∈ C ↔ p = f base ∨ p = f tip) := by sorry

end OMA.S_oeis_a396884_c2
