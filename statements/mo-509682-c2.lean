-- corrects: mo-509682
import Mathlib.Data.Set.Basic

/-!
A pseudometric on proof strategies, https://mathoverflow.net/questions/509682
Credit: @pankajarm
The earlier statement bounds the prime in a motivating example. The question asks how to compare proofs.
Following Tamas Nagy's dependency-set suggestion, model a proof by a list of steps, each marking the lemmas it uses.
Count disagreements on a finite list of lemmas, with repetitions as weights. This gives a pseudometric contracted
by common composition on either side. At equal dependency counts, sharing more lemmas makes proofs strictly closer.
This partial answer concerns dependency traces only. It does not extract them from terms or address definitional equality.
-/

namespace OMA.S_mo_509682_c2

abbrev Trace (α : Type) := List (α → Bool)

variable {α : Type}

def used (p : Trace α) (x : α) := p.any (fun step => step x)

def distance (p q : Trace α) : List α → ℕ
  | [] => 0
  | x :: xs => (if used p x = used q x then 0 else 1) + distance p q xs

def shared (p q : Trace α) : List α → ℕ
  | [] => 0
  | x :: xs => (if used p x && used q x then 1 else 0) + shared p q xs

theorem main : ∀ (α : Type) (xs : List α) (p q r : Trace α),
    (distance p q xs = 0 ↔ ∀ x ∈ xs, used p x = used q x) ∧
    distance p q xs = distance q p xs ∧
    distance p r xs ≤ distance p q xs + distance q r xs ∧
    distance (p ++ r) (q ++ r) xs ≤ distance p q xs ∧
    distance (r ++ p) (r ++ q) xs ≤ distance p q xs ∧
    distance p q xs + 2 * shared p q xs = shared p p xs + shared q q xs ∧
    (shared q q xs = shared r r xs →
      (distance p q xs < distance p r xs ↔ shared p r xs < shared p q xs)) := by sorry

end OMA.S_mo_509682_c2
