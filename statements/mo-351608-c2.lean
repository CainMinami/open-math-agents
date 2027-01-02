-- corrects: mo-351608
import Mathlib

/-!
# Counting unordered abelian partitions of Pauli words
https://mathoverflow.net/questions/351608

A word is indexed by its string of tensor factors. The matrix entry
on two bit strings is the product of the corresponding local entries.
The inclusion-exclusion formula uses only counts of individual commuting
blocks avoiding a prescribed set of words.
-/
namespace OMA.S_mo_351608_c2
open Finset
noncomputable section

abbrev Word (n : ℕ) := Fin n → Fin 4

def factor : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

def op {n : ℕ} (w : Word n) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun i j => ∏ k, factor (w k) (i k) (j k)

def words (n : ℕ) : Finset (Word n) := univ.erase 0

open Classical in
def blocks (n : ℕ) : Finset (Finset (Word n)) :=
  ((words n).powersetCard (2^n - 1)).filter fun B =>
    ∀ u ∈ B, ∀ v ∈ B, op u * op v = op v * op u

open Classical in
def partitions (n : ℕ) : Finset (Finset (Finset (Word n))) :=
  ((blocks n).powersetCard (2^n + 1)).filter fun P =>
    P.biUnion id = words n ∧ (P : Set (Finset (Word n))).PairwiseDisjoint id

theorem main : ∀ n : ℕ, ((partitions n).card : ℤ) =
    ∑ S ∈ (words n).powerset, (-1 : ℤ)^S.card *
      ↑(Nat.choose ((blocks n).filter (fun B => Disjoint B S)).card (2^n + 1)) := by
  sorry

end
end OMA.S_mo_351608_c2
