-- corrects: mo-312612
import Mathlib

/-!
# Inefficient covering by translates
https://mathoverflow.net/questions/312612

For each dimension the first positive coefficient of the inclusion-exclusion
sum below gives the minimum number of translates. Each summand needs only the
number of single translates missing a prescribed set of points. The second
assertion gives a lower bound without evaluating that exponential sum.
-/

namespace OMA.S_mo_312612_c2

abbrev Point (n : ℕ) := Fin n → ZMod 3

def Hits {n : ℕ} (t x : Point n) : Prop :=
  ∀ i, x i - t i = 0 ∨ x i - t i = 1

def Covers {n : ℕ} (T : Finset (Point n)) : Prop :=
  ∀ x, ∃ t ∈ T, Hits t x

open scoped Classical in
noncomputable def avoidanceSum (n k : ℕ) : ℤ :=
  ∑ A ∈ (Finset.univ : Finset (Point n)).powerset,
    (-1 : ℤ) ^ A.card *
      (Nat.choose (Finset.univ.filter (fun t : Point n => ∀ x ∈ A, ¬ Hits t x)).card k : ℤ)

def lower : ℕ → ℕ
  | 0 => 1
  | n + 1 => (3 * lower n + 1) / 2

theorem main : ∀ n : ℕ, ∃ m : ℕ,
    IsLeast {k | ∃ T : Finset (Point n), Covers T ∧ T.card = k} m ∧
    IsLeast {k | 0 < avoidanceSum n k} m ∧
    lower n ≤ m ∧ (1 ≤ n → 4 * 3 ^ n ≤ 3 * 2 ^ n * m) := by
  sorry

end OMA.S_mo_312612_c2
