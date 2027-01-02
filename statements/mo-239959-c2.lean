-- corrects: mo-239959
import Mathlib

/-!
MathOverflow 239959, https://mathoverflow.net/questions/239959

We use closed lattice cubes and independent uniform draws with replacement.
A collision is a common output anywhere in the lattice. Unimodularity gives
each such output a unique preimage in each copy. For coverage we count only
points of the target cube. The mean time to reach the quota is expressed
by the tail sum, starting with the empty sample at time zero.

The formulas use only single-matrix incidences and subsets of reachable
target points. They are exact for each dimension, with no efficiency claim.
-/

namespace OMA.S_mo_239959_c2
noncomputable section
open Finset

def cube (n : ℕ) (a : ℝ) : Finset (Fin n → ℤ) :=
  Icc (fun _ => 0) (fun _ => ⌊a⌋)

def matrices (n : ℕ) (b : ℝ) : Finset (Matrix (Fin n) (Fin n) ℤ) :=
  ((Icc (fun _ _ => -⌊b⌋) (fun _ _ => ⌊b⌋) : Finset (Fin n → Fin n → ℤ)).image
    Matrix.of).filter fun A => |A.det| = 1

def copies (n : ℕ) (c ε : ℝ) (A : ↥(matrices n (c + ε))) : Finset (Fin n → ℤ) :=
  (cube n (c - ε)).image (fun x => A.val.mulVec x)

variable {X I : Type} [DecidableEq X] [Fintype I]

def supportOf (F : I → Finset X) := univ.biUnion F

def hit (F : I → Finset X) (x : X) : ℝ :=
  (∑ i, if x ∈ F i then (1 : ℝ) else 0) / Fintype.card I

def covered (F : I → Finset X) (C : Finset X) {k : ℕ} (f : Fin k → I) :=
  C ∩ univ.biUnion (fun j => F (f j))

def tailProb (F : I → Finset X) (C : Finset X) (q : ℝ) (k : ℕ) : ℝ :=
  (∑ f : Fin k → I, if ((covered F C f).card : ℝ) < q then (1 : ℝ) else 0) /
    (Fintype.card I : ℝ) ^ k

def avoid (F : I → Finset X) (S : Finset X) : ℝ :=
  (∑ i, if Disjoint S (F i) then (1 : ℝ) else 0) / Fintype.card I

/-- Binomial inversion of the failure indicator as a function of the number
of missed points among the d reachable ones. -/
def weight (d : ℕ) (q : ℝ) (t : ℕ) : ℝ :=
  (if ((d - t : ℕ) : ℝ) < q then 1 else 0) -
    ∑ i ∈ (range t).attach, (t.choose i.val : ℝ) * weight d q i.val
termination_by t
decreasing_by exact mem_range.mp i.property

def failureFormula (F : I → Finset X) (D : Finset X) (q : ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ D.powerset, weight D.card q S.card * avoid F S ^ k

def meanFormula (F : I → Finset X) (D : Finset X) (q : ℝ) : ℝ :=
  ∑ S ∈ D.powerset.erase ∅, weight D.card q S.card / (1 - avoid F S)

def minimumFormula (F : I → Finset X) (D : Finset X) (q : ℝ) : ℕ :=
  sInf {k : ℕ | k ≤ Fintype.card I ∧ failureFormula F D q k < 1}

theorem main :
    ∀ (n : ℕ) (c ε α : ℝ), 0 < n → 0 < c → 0 < ε → 1 < α → 1 ≤ c + ε →
    let M := matrices n (c + ε)
    let F := copies n c ε
    let C := cube n c
    let D := C ∩ supportOf F
    let q := (1 - 1 / (n : ℝ) ^ α) * C.card
    let m := minimumFormula F D q
    M.Nonempty ∧
    (∀ i : ↥M, (F i).card = (cube n (c - ε)).card) ∧
    (∑ i : ↥M, ∑ j : ↥M, ((F i ∩ F j).card : ℝ)) / (M.card : ℝ) ^ 2 =
      (∑ x ∈ supportOf F, hit F x ^ 2) ∧
    (∀ k, tailProb F C q k = failureFormula F D q k) ∧
    (((D.card : ℝ) < q) →
      (∀ k, tailProb F C q k = 1) ∧
      ¬ ∃ (k : ℕ) (f : Fin k → ↥M), q ≤ ((covered F C f).card : ℝ)) ∧
    (q ≤ (D.card : ℝ) →
      HasSum (tailProb F C q) (meanFormula F D q) ∧
      IsLeast {k : ℕ | ∃ f : Fin k → ↥M, q ≤ ((covered F C f).card : ℝ)} m ∧
      m ≤ M.card ∧
      (m : ℝ) ≤ meanFormula F D q ∧
      (1 - 1 / (n : ℝ) ^ α) * ((⌊c⌋ + 1).toNat : ℝ) ^ n ≤
        (m : ℝ) * ((⌊c - ε⌋ + 1).toNat : ℝ) ^ n) := by sorry

end
end OMA.S_mo_239959_c2
