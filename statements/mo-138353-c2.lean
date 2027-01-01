-- corrects: mo-138353
import Mathlib

/-!
MathOverflow 138353, https://mathoverflow.net/questions/138353

We use positive words (no identity adjoined). The cost of a linear combination is
the maximum number of multiplications in any of its words, with coefficients
and additions free. Thus the input matrices are available at cost zero.
The algorithm uses finite sets of columns and exact complex
rank tests. Its answer is zero also when no matrix unit is present.
-/

namespace OMA.S_mo_138353_c2

open Module
noncomputable section

abbrev Mat (D : ℕ) := Matrix (Fin D) (Fin D) ℂ

variable {D n : ℕ} (M : Fin n → Mat D)

/-- The mathematical specification, independently of the finite search. -/
def words (k : ℕ) : Submodule ℂ (Mat D) :=
  Submodule.span ℂ {X | ∃ w : List (Fin n), w ≠ [] ∧ w.length ≤ k + 1 ∧ X = (w.map M).prod}

def generated : Submodule ℂ (Mat D) :=
  Submodule.span ℂ {X | ∃ w : List (Fin n), w ≠ [] ∧ X = (w.map M).prod}

/-- Keep old columns and prepend each generator to each column. -/
def columns : ℕ → Finset (Mat D)
  | 0 => Finset.univ.image M
  | k + 1 => columns k ∪ Finset.univ.biUnion fun i => (columns k).image (M i * ·)

def space (s : Finset (Mat D)) := Submodule.span ℂ (s : Set (Mat D))

/-- Column rank after treating each matrix as a vector with D² coordinates. -/
def colRank (s : Finset (Mat D)) := finrank ℂ (space s)

def passes (s : Finset (Mat D)) (X : Mat D) : Prop :=
  colRank (insert X s) = colRank s

def unitAt (p : Fin D × Fin D) : Mat D := Matrix.single p.1 p.2 1

open Classical in
/-- One past the last failed budget, or zero if all budgets suffice. -/
def answer (b : ℕ) : ℕ :=
  ((Finset.range b).filter fun k =>
    ∃ p : Fin D × Fin D, passes (columns M b) (unitAt p) ∧
      ¬ passes (columns M k) (unitAt p)).sup Nat.succ

theorem main :
    ∀ (D n : ℕ) (M : Fin n → Mat D), LinearIndependent ℂ M → generated M ≠ ⊤ →
      let b := D ^ 2 - 1 - n
      space (columns M b) = generated M ∧
      colRank (columns M b) = finrank ℂ (generated M) ∧
      answer M b ≤ finrank ℂ (generated M) - n ∧
      ∀ k : ℕ, answer M b ≤ k ↔
        ∀ p : Fin D × Fin D, unitAt p ∈ generated M → unitAt p ∈ words M k := by
  sorry

end
end OMA.S_mo_138353_c2
