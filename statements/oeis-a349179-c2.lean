-- corrects: oeis-a349179
import Mathlib

/-!
# Records of integral harmonic means of divisors and highly composite numbers (OEIS A349179)

Source: OEIS A349179, "Numbers with a record number of nonempty subsets of divisors whose harmonic
mean is an integer (A339665)", comment of Nov 11 2021: "Conjecture: a(n) = A002182(n-2) for n >= 9."

**What was wrong.** The earlier record condition was also true for k = 0, where there is nothing to
compare with. So 0 was in the set of records below 36, and the statement was refuted by that.

**What changed.** A record position is now at least 1, and `main` is the printed formula between the
two increasing enumerations.

Notes.
* The harmonic mean of a nonempty finite set s of divisors is |s| divided by the sum of the 1/d over
  d in s.
* A002182 is the sequence of highly composite numbers, 1, 2, 4, 6, 12, 24, 36, ... Both sequences
  have offset 1 and `Nat.nth` counts from 0, hence the indices n - 1 and n - 3.
* If there were only finitely many records, `Nat.nth` would give 0 from some index on, and the
  statement would be false, as it should be.
* Checked by computer: the definition gives the 18 listed terms up to 1260, and the formula holds
  for them from n = 9 on. It fails for n = 3, ..., 8, so the bound 9 is the right one.
-/

namespace OMA.S_oeis_a349179_c2

/-- A339665: the number of nonempty sets of divisors of `k` with integral harmonic mean. -/
noncomputable def count (k : ℕ) : ℕ :=
  Set.ncard {s : Finset ℕ | s ⊆ k.divisors ∧ s.Nonempty ∧
    ∃ z : ℕ, (s.card : ℚ) / (∑ d ∈ s, (d : ℚ)⁻¹) = z}

/-- A349179: the positions of the strict records of `count` among the positive integers. -/
def IsRecord (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ m : ℕ, 1 ≤ m → m < k → count m < count k

/-- A002182: the highly composite numbers. -/
def HighlyComposite (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ m : ℕ, 1 ≤ m → m < k → m.divisors.card < k.divisors.card

/-- The conjecture of OEIS A349179: `a(n) = A002182(n - 2)` for `n ≥ 9`. -/
theorem main :
    ∀ n : ℕ, 9 ≤ n → Nat.nth IsRecord (n - 1) = Nat.nth HighlyComposite (n - 3) := by
  sorry

end OMA.S_oeis_a349179_c2
