-- corrects: mo-302318
import Mathlib

/-!
MathOverflow 302318, David S. Newman. A slot (k,a) represents the term
of degree k*a in factor k. For degree 2m, group the Cauchy expansion by
whether a part exceeds m. Such a part is unique and has multiplicity one.
The formula optimizes all those factors simultaneously by absolute values.
-/
namespace OMA.S_mo_302318_c2

abbrev Slot := ℕ × ℕ
abbrev Signs := Slot → Bool

/-- Partitions of d with parts at most k, listing only positive multiplicities.
The zero choice takes the constant 1 and adds no slot. -/
def rows : ℕ → ℕ → List (List Slot)
  | 0, d => if d = 0 then [[]] else []
  | k+1, d => rows k d ++ (List.range (d / (k+1))).flatMap fun j =>
      (rows k (d - (k+1)*(j+1))).map ((k+1,j+1) :: ·)

def sign (e : Signs) (u : Slot) : ℤ := if e u then -1 else 1

def partialCoeff (e : Signs) (k d : ℕ) : ℤ :=
  ((rows k d).map fun r => (r.map (sign e)).prod).sum

/-- Index by the degree left after taking the unique large part. -/
def coefficient (m : ℕ) (e : Signs) : ℤ :=
  partialCoeff e m (2*m) +
    ∑ d ∈ Finset.range m, sign e (2*m-d,1) * partialCoeff e m d

/-- Ordinary unrestricted partition number at 2m. -/
def partitionCount (m : ℕ) : ℕ :=
  (rows m (2*m)).length + ∑ d ∈ Finset.range m, (rows m d).length

def slots (m : ℕ) : Finset Slot :=
  ((Finset.Icc 1 m) ×ˢ (Finset.Icc 1 (2*m))).filter fun u => u.1*u.2 ≤ 2*m

def score (m : ℕ) (t : Finset Slot) : ℤ :=
  let e : Signs := fun u => decide (u ∈ t)
  partialCoeff e m (2*m) - ∑ d ∈ Finset.range m, |partialCoeff e m d|

def minimumFormula (m : ℕ) : ℤ :=
  (slots m).powerset.inf' ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩ (score m)

theorem main : ∀ m : ℕ, 0 < m →
    IsLeast (Set.range (coefficient m)) (minimumFormula m) ∧
    (minimumFormula m = -(partitionCount m : ℤ) ↔ m ≤ 3) := by sorry

end OMA.S_mo_302318_c2
