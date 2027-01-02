-- corrects: mo-304316
import Mathlib

/-!
MathOverflow 304316. A path determinant for the monomial basis of QSym.
For a composition a, monomial sums over strictly increasing variable indices,
starting at lower bound j. Taking x to be the indeterminates gives the
polynomial identity in every finite alphabet. States (i,j) record how many
parts have been used and the least available letter. Each edge picks k ≥ j
and advances to (i+1,k+1), so the order of the parts is preserved.
-/
namespace OMA.S_mo_304316_c2
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}

def monomial (x : Fin n → R) : List ℕ → ℕ → R
  | [], _ => 1
  | p :: ps, j => ∑ k : Fin n, if j ≤ k.val then
      x k ^ p * monomial x ps (k.val + 1) else 0

abbrev State (a : List ℕ) (n : ℕ) := Fin (a.length + 1) × Fin (n + 1)

def edges (a : List ℕ) (x : Fin n → R) :
    Matrix (State a n) (State a n) R := Matrix.of fun s t =>
  if h : s.1.val < a.length then
    ∑ k : Fin n, if s.2.val ≤ k.val ∧ t = (⟨s.1.val + 1, by omega⟩, k.succ)
      then x k ^ a[s.1.val] else 0
  else 0

def terminal (a : List ℕ) (n : ℕ) (s : State a n) : R :=
  if s.1.val = a.length then 1 else 0

theorem main : ∀ {R : Type} [CommRing R] (a : List ℕ) (_ : ∀ p ∈ a, 0 < p)
    {n : ℕ} (x : Fin n → R),
    monomial x a 0 =
      ((1 - edges a x).updateCol (0, 0) (terminal a n)).det := by sorry
end OMA.S_mo_304316_c2
