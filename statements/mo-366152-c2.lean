-- corrects: mo-366152
import Mathlib

/-!
# Continued fractions and class groups

https://mathoverflow.net/questions/366152

For positive nonsquare radicands as in the question, there is an obstruction to
the proposed connection. A negative Pell solution gives agreement of all the
torsion groups, but the converse fails. In fact, for every n ≥ 1, the two
radicands n² + 1 and 4(n² + 1) give the very same quadratic field, while both
the period parity and negative Pell solubility change. Passing from the order
ℤ[√d] to the maximal order loses information when d has square factors.
-/

namespace OMA.S_mo_366152_c2

open NumberField
open scoped nonZeroDivisors
noncomputable section

def NegativePell (d : ℕ) : Prop :=
  ∃ x y : ℤ, x ^ 2 - (d : ℤ) * y ^ 2 = -1

/-- The next complete quotient in a simple continued fraction. -/
def nextQuot (x : ℝ) : ℝ := (x - ⌊x⌋)⁻¹

def digit (d i : ℕ) : ℤ := ⌊nextQuot^[i] (Real.sqrt d)⌋

/-- Least positive eventual period of the partial quotients. -/
def HasPeriod (d p : ℕ) : Prop :=
  IsLeast {q : ℕ | 0 < q ∧ ∃ N : ℕ, ∀ i ≥ N, digit d (i + q) = digit d i} p

/-- For nonsquare d, this specifies ℚ(√d) up to isomorphism. -/
def IsSqrtField (d : ℕ) (K : Type) [Field K] [NumberField K] : Prop :=
  Module.finrank ℚ K = 2 ∧ ∃ r : K, r ^ 2 = (d : K)

/-- In a real quadratic field positive norm means equal signs at the
two real places, so one can choose a totally positive generator up to sign. -/
def positiveNorm (K : Type) [Field K] [NumberField K] : Subgroup Kˣ where
  carrier := {x | 0 < Algebra.norm ℚ (x : K)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change 0 < Algebra.norm ℚ ((a * b : Kˣ) : K)
    rw [Units.val_mul, map_mul]
    exact mul_pos ha hb
  inv_mem' := by
    intro a ha
    change 0 < Algebra.norm ℚ ((a⁻¹ : Kˣ) : K)
    rw [Units.val_inv_eq_inv_val, Algebra.norm_inv]
    exact inv_pos.mpr ha

abbrev NarrowClassGroup (K : Type) [Field K] [NumberField K] :=
  (FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ (positiveNorm K).map (toPrincipalIdeal (𝓞 K) K)

abbrev torsion (G : Type) [CommGroup G] (m : ℕ) : Subgroup G :=
  (powMonoidHom (α := G) m).ker

def TorsionAgrees (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ k : ℕ, 1 ≤ k → Nonempty
    (torsion (ClassGroup (𝓞 K)) (2 ^ k) ≃* torsion (NarrowClassGroup K) (2 ^ k))

theorem main :
    (∀ d : ℕ, 0 < d → ¬ IsSquare d → NegativePell d →
      ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsSqrtField d K ∧ TorsionAgrees K) ∧
    (∀ n : ℕ, 0 < n →
      let d := n ^ 2 + 1
      ¬ IsSquare d ∧ ¬ IsSquare (4 * d) ∧
      HasPeriod d 1 ∧ HasPeriod (4 * d) 2 ∧
      NegativePell d ∧ ¬ NegativePell (4 * d) ∧
      ∃ (K : Type) (_ : Field K) (_ : NumberField K),
        IsSqrtField d K ∧ IsSqrtField (4 * d) K ∧ TorsionAgrees K) := by
  sorry

end
end OMA.S_mo_366152_c2
