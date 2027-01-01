-- corrects: mo-357536
import Mathlib

/-!
MathOverflow 357536 asks for a better method than pairwise row additions.
We optimize total Hamming weight at fixed dimensions. Enumerate the binary
row combinations, try all ordered m-tuples of these words, and retain those
that generate every original row. Return all ties at the minimum cost.
This is an exponential exact algorithm, with no efficiency claim.
The last clause asks for a strict improvement even at a pairwise local minimum.
-/

namespace OMA.S_mo_357536_c2

abbrev BinaryMatrix (m n : ℕ) := Fin m → Fin n → ZMod 2

variable {m n : ℕ}

def weight (v : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun j => v j ≠ 0).card

def cost (A : BinaryMatrix m n) : ℕ := ∑ i, weight (A i)

def rowSpace (A : BinaryMatrix m n) :=
  Submodule.span (ZMod 2) (Set.range A)

def words (A : BinaryMatrix m n) : Finset (Fin n → ZMod 2) :=
  Finset.univ.image fun c : Fin m → ZMod 2 => ∑ i, c i • A i

def candidates (A : BinaryMatrix m n) : Finset (BinaryMatrix m n) :=
  (Fintype.piFinset fun _ : Fin m => words A).filter fun B =>
    ∀ i, A i ∈ words B

def sparsify (A : BinaryMatrix m n) : Finset (BinaryMatrix m n) :=
  let pool := insert A (candidates A)
  let costs := pool.image cost
  let best := costs.min' ⟨cost A, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
  pool.filter fun B => cost B = best

theorem main :
    (∀ m n : ℕ, ∀ A : BinaryMatrix m n, (sparsify A).Nonempty ∧
      ∀ B ∈ sparsify A, rowSpace B = rowSpace A ∧
        ∀ C : BinaryMatrix m n, rowSpace C = rowSpace A → cost B ≤ cost C) ∧
    (∃ A : BinaryMatrix 3 4,
      (∀ i j, i ≠ j → weight (A i) ≤ weight (A i + A j)) ∧
      ∀ B ∈ sparsify A, cost B < cost A) := by sorry

end OMA.S_mo_357536_c2
