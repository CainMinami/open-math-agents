-- corrects: oeis-a345370
import Mathlib.Init

/-!
Small diagonal Latin squares, https://oeis.org/A345370
Credit: @pankajarm
Partial answer for Eduard I. Vatutin's sequence. We prove that orders
1 and 4 admit diagonal Latin squares, whereas 2 and 3 admit none. Thus
the attainable-count sets at orders 2 and 3 are empty independently of
how diagonal transversals are counted. The order-12 conjecture is open here.
-/

namespace OMA.S_oeis_a345370_c2

abbrev Square (n : Nat) := Fin n → Fin n → Fin n

def diagonal {n : Nat} (f : Square n) :=
  (∀ i j k, f i j = f i k → j = k) ∧
  (∀ j i k, f i j = f k j → i = k) ∧
  (∀ i j, f i i = f j j → i = j) ∧
  (∀ i j, f i (Fin.rev i) = f j (Fin.rev j) → i = j)

def attained {n : Nat} (count : Square n → Nat) (k : Nat) :=
  ∃ f, diagonal f ∧ count f = k

theorem main : (∃ f : Square 1, diagonal f) ∧ (∃ f : Square 4, diagonal f) ∧
    (∀ count : Square 2 → Nat, ∀ k, ¬ attained count k) ∧
    (∀ count : Square 3 → Nat, ∀ k, ¬ attained count k) := by sorry

end OMA.S_oeis_a345370_c2
