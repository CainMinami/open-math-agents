-- corrects: oeis-a211343
import Mathlib

/-!
Omar E. Pol's two conjectures at https://oeis.org/A211343.
We also give the odd-divisor correspondence recorded by Jaap Spies
at https://oeis.org/A109814, so the last column has an independent
arithmetic characterization. Entries before the column starts are zero.
-/
namespace OMA.S_oeis_a211343_c2

def T (n k : ℕ) : ℕ :=
  let b := k * (k + 1) / 2
  if b ≤ n ∧ k ∣ n - b then (n - b) / k + 1 else 0

def Parts (n k a : ℕ) : Prop :=
  0 < a ∧ ∑ i ∈ Finset.range k, (a + i) = n

noncomputable def A109814 (n : ℕ) : ℕ :=
  sSup {k : ℕ | 0 < k ∧ ∃ a, Parts n k a}

def columns (n : ℕ) : Set ℕ := {k | 0 < k ∧ 0 < T n k}

def odds (n : ℕ) : Set ℕ := {d | d ∣ n ∧ Odd d}

def width (n d : ℕ) : ℕ := min d (2 * n / d)

theorem main : ∀ n : ℕ, 0 < n →
    (∀ k : ℕ, 0 < k → ∀ a, Parts n k a ↔ 0 < T n k ∧ a = T n k) ∧
    IsGreatest (columns n) (A109814 n) ∧
    Set.BijOn (width n) (odds n) (columns n) ∧
    IsGreatest (width n '' odds n) (A109814 n) := by sorry

end OMA.S_oeis_a211343_c2
