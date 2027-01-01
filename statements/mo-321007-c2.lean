-- corrects: mo-321007
import Mathlib

/-!
MathOverflow 321007. Write n = m + 1 and single out the vertex none.
In the permutation tensor basis the tensor square of the augmentation
module consists of matrices with both margins zero (the tensors
(e_i - e_none) ⊗ (e_j - e_none) give arbitrary interior entries).
The symmetric zero-diagonal block is the two-row Specht model (n-2,2),
the kernel of vertex incidence on unordered pairs. The hook (n-2,1,1)
occurs in the alternating block only.

The two coordinate maps below specify bases by inverse images of unit
vectors. For the two-row block omit any one interior edge p, leaving
choose (n-1) 2 - 1 = n(n-3)/2 coordinates. For the augmentation block
use the usual differences e_i - e_none.
-/
namespace OMA.S_mo_321007_c2

abbrev V (m : ℕ) := Option (Fin m)
abbrev Mat (m : ℕ) := V m → V m → ℚ
abbrev Edge (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

variable {m : ℕ}

def Tensor (A : Mat m) : Prop :=
  (∀ i, ∑ j, A i j = 0) ∧ (∀ j, ∑ i, A i j = 0)

def Block (s : ℚ) (A : Mat m) : Prop :=
  Tensor A ∧ (∀ i j, A j i = s * A i j) ∧ ∀ i, A i i = 0

def entry (A : Mat m) (e : Edge m) : ℚ := A (some e.val.1) (some e.val.2)

def naturalPart (c : ℚ) (v : V m → ℚ) : Mat m :=
  fun i j => if i = j then -(m : ℚ) * c - (m - 1 : ℚ) * v i
             else c + v i + v j

def assemble (x : Mat m × ℚ × (V m → ℚ) × Mat m) : Mat m :=
  fun i j => x.1 i j + naturalPart x.2.1 x.2.2.1 i j + x.2.2.2 i j

def adapted (x : Mat m × ℚ × (V m → ℚ) × Mat m) : Prop :=
  Block (-1) x.1 ∧ (∑ i, x.2.2.1 i) = 0 ∧ Block 1 x.2.2.2

def relabel (g : Equiv.Perm (V m)) (A : Mat m) : Mat m :=
  fun i j => A (g.symm i) (g.symm j)

abbrev Core (m : ℕ) := Fin m → Fin m → ℚ

def spike (p : Edge m) : Core m :=
  fun i j => if p.val.1 = i then (if p.val.2 = j then 1 else 0) else 0

def reflect (s : ℚ) (U : Core m) : Core m := fun i j => U i j + s * U j i

def extend (D : Core m) : Mat m
  | none, none => 0
  | some i, none => -∑ j, D i j
  | none, some j => -∑ i, D i j
  | some i, some j => D i j

/-- In the difference basis, symmetrize the difference of two edge matrices.
The extra row and column convert back to permutation coordinates. -/
def twoRowVector (p e : Edge m) : Mat m :=
  extend (reflect 1 (fun i j => spike e i j - spike p i j))

theorem main : ∀ m : ℕ, 3 ≤ m → ∀ p : Edge m,
    Set.BijOn (@assemble m) {x | adapted x} {A | Tensor A} ∧
    Set.BijOn (@entry m) {A | Block (-1) A} Set.univ ∧
    Set.BijOn (fun A (e : {e : Edge m // e ≠ p}) => entry A e.val)
      {A | Block 1 A} Set.univ ∧
    (∀ e : Edge m, e ≠ p → Block 1 (twoRowVector p e) ∧
      ∀ q : Edge m, q ≠ p → entry (twoRowVector p e) q = if q = e then 1 else 0) ∧
    ∀ (g : Equiv.Perm (V m)) (K : Mat m) (c : ℚ) (v : V m → ℚ) (R : Mat m),
      adapted (K,c,v,R) →
      adapted (relabel g K,c,v ∘ g.symm,relabel g R) ∧
      relabel g (assemble (K,c,v,R)) =
        assemble (relabel g K,c,v ∘ g.symm,relabel g R) := by
  sorry
end OMA.S_mo_321007_c2
