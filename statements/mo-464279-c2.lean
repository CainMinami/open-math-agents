-- corrects: mo-464279
import Mathlib

/-!
MathOverflow 464279, Sayan Dutta. We answer the general exact-formula question.
A binary polynomial is encoded by its set S of exponents. By the Cauchy product,
the coefficient at j in its square counts ordered pairs from S summing to j.
The formula uses only diagonals of the full exponent grid. Each choice of r
cells on one diagonal forces the presence of all their endpoint exponents.
Repeated endpoint sets are merged before inclusion-exclusion.
-/
namespace OMA.S_mo_464279_c2
open Finset

def diagCells (U : Finset ℕ) (j : ℕ) :=
  (U ×ˢ U).filter fun p => p.1 + p.2 = j

def thickness (n : ℕ) (S : Finset ℕ) :=
  (range (2*n+1)).sup fun j => (diagCells S j).card

def T (n k : ℕ) :=
  ((range (n+1)).powerset.filter fun S => thickness n S = k).card

def ends (P : Finset (ℕ × ℕ)) := P.image Prod.fst ∪ P.image Prod.snd

def blocks (n r : ℕ) :=
  (range (2*n+1)).biUnion fun j =>
    (powersetCard r (diagCells (range (n+1)) j)).image ends

def F (n r : ℕ) : ℤ :=
  ∑ A ∈ (blocks n r).powerset, (-1 : ℤ)^A.card * 2^(n+1 - (A.biUnion id).card)

theorem main : ∀ n k : ℕ, (T n k : ℤ) = F n (k+1) - F n k := by sorry

end OMA.S_mo_464279_c2
