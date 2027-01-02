-- corrects: oeis-a269746
import Mathlib

/-!
OEIS A269746 and A269745 label the two edges from bottom left through
the apex to the right by 1 through 2n-1. Both entries characterize
admissibility by absence of nonconstant three-term arithmetic progressions.
On line k the reflected square has min(k, 2n-k) points. Reflection
pairs them off except for a base point precisely when the length is odd.
Thus the triangle keeps the ceiling of half this length, as in A269746's
Python program. All ties count, including sets absent from the example table.
-/

namespace OMA.S_oeis_a269746_c2

def admissible (n : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.Icc 1 (2*n-1) ∧
  ∀ a ∈ S, ∀ b ∈ S, a < b → b + (b-a) ∉ S

def score (weight : ℕ → ℕ) (n : ℕ) (S : Finset ℕ) : ℕ :=
  ((List.range (2*n-1)).map fun i =>
    if i+1 ∈ S then weight (min (i+1) (2*n-(i+1))) else 0).sum

def optimal (weight : ℕ → ℕ) (n : ℕ) (S : Finset ℕ) : Prop :=
  admissible n S ∧ ∀ T : Finset ℕ, admissible n T →
    score weight n T ≤ score weight n S

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ,
    optimal (fun m => (m+1)/2) n S ↔ optimal id n S := by sorry

end OMA.S_oeis_a269746_c2
