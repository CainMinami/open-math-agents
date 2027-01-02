-- corrects: mo-448180
import Mathlib

/-!
MathOverflow 448180. A list represents the multiset of its entries.
Compute all maximizing rank selections by a recurrence on remaining
multiplicities, and test Stanley's comparison for arbitrary products.
-/
namespace OMA.S_mo_448180_c2

def ranks (M : List ℤ) := Finset.Icc 1 (M.length - 1)

def step (a : Option ℤ) (x : ℤ) : Bool :=
  match a with
  | none => false
  | some y => decide (x < y)

/-- At index i compare the previous letter with the next one.
At i = 0 the first letter has no predecessor. -/
def matchesAt (S : Finset ℕ) (i : ℕ) (a : Option ℤ) : List ℤ → Bool
  | [] => true
  | x :: xs => (step a x == decide (i ∈ S)) && matchesAt S (i+1) (some x) xs

def beta (M : List ℤ) (S : Finset ℕ) : ℕ :=
  (M.permutations'.toFinset.filter (fun w => matchesAt S 0 none w)).card

/-- Branch once per distinct eligible letter, deleting one copy. -/
def score (S : Finset ℕ) (i : ℕ) (a : Option ℤ) (M : List ℤ) : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ x ∈ M.toFinset, if step a x = decide (i ∈ S) then
      score S (i+1) (some x) (M.erase x) n else 0

def winners (M : List ℤ) : Finset (Finset ℕ) :=
  let C := (ranks M).powerset
  let f := fun S => score S 0 none M M.length
  C.filter fun S => f S = C.sup f

def omegaSet (M : List ℤ) (S : Finset ℕ) :=
  (Finset.Icc 1 (M.length - 2)).filter fun i =>
    decide (i ∈ S) ≠ decide (i+1 ∈ S)

theorem main :
    (∀ (M : List ℤ) (S : Finset ℕ), S ∈ winners M ↔
      S ⊆ ranks M ∧ ∀ T ⊆ ranks M, beta M T ≤ beta M S) ∧
    (∃ (M : List ℤ) (S : Finset ℕ), S ⊆ ranks M ∧
      ∀ T ∈ ({(ranks M).filter Odd, (ranks M).filter Even} : Finset (Finset ℕ)),
        omegaSet M S ⊂ omegaSet M T ∧ beta M T < beta M S) := by sorry

end OMA.S_mo_448180_c2
