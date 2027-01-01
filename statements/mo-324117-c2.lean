-- corrects: mo-324117
import Mathlib

/-!
Formalize ignorance (MathOverflow 324117, Martin Rubey).

We model an explicit description of the codomain as a finite set supplied to
the algorithm. Outputs live in an ambient type so that we can intervene on
this input while keeping the word fixed. Ignorance means noninterference:
changing the supplied set cannot affect the result. This tests genuine
dependence, not unused reads or information hardcoded in the program.

The intended zero-based binary rank uses bit times place value. The printed
exponent in the post gives the same index to both one-letter words.
The theorem separates the algorithms even under same-cardinality changes
and rules out recovering this distinction from the computed map alone.
-/

namespace OMA.S_mo_324117_c2

def Ignorant {X Y : Type} (A : Set X) (p : Finset Y → X → Option Y) : Prop :=
  ∀ x ∈ A, ∀ B C, p B x = p C x

def words (n : ℕ) : Set (List Bool) := {w | w.length = n}

def comps (n : ℕ) : Set (List ℕ) :=
  {c | (∀ a ∈ c, 0 < a) ∧ c.sum = n + 1}

def run : List Bool → ℕ → List ℕ
  | [], i => [i]
  | false :: w, i => i :: run w 1
  | true :: w, i => run w (i + 1)

def scan (_ : Finset (List ℕ)) (w : List Bool) : Option (List ℕ) :=
  some (run w 1)

def rank : List Bool → ℕ
  | [] => 0
  | false :: w => rank w
  | true :: w => 2 ^ w.length + rank w

def lookup (B : Finset (List ℕ)) (w : List Bool) : Option (List ℕ) :=
  (B.sort (· ≤ ·))[rank w]?

theorem main : ∀ n : ℕ,
    Set.BijOn (fun w => run w 1) (words n) (comps n) ∧
    Ignorant (words n) scan ∧ ¬ Ignorant (words n) lookup ∧
    ∃ B : Finset (List ℕ), (↑B : Set (List ℕ)) = comps n ∧
      (∀ w ∈ words n, lookup B w = scan B w) ∧
      (∃ C : Finset (List ℕ), C.card = B.card ∧
        ∀ w ∈ words n, lookup C w ≠ lookup B w) ∧
      ¬ ∃ P : ((↥(words n)) → Option (List ℕ)) → Prop,
        ∀ p : Finset (List ℕ) → List Bool → Option (List ℕ),
          P (fun w => p B w.val) ↔ Ignorant (words n) p := by sorry

end OMA.S_mo_324117_c2
