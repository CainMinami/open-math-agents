-- corrects: mo-221963
import Mathlib

/-!
# On sets of coprime numbers
MathOverflow 221963, ECqwq. We maximize over families, with pairwise
coprimality inside each block and strict endpoints. The first bounds are
packing and covering estimates, followed by an exact dense regime.
For the second question we locate the sharp real cutoff (including its
endpoint). The final uniform estimate gives the asymptotic equivalent 1.
-/

namespace OMA.S_mo_221963_c2

open Finset Filter

def window (n : ℕ) := Ioo (n / 2) n

def primes (n : ℕ) := (window n).filter Nat.Prime

def primeCount (n : ℕ) := (primes n).card

noncomputable def blocks (c n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((window n).powersetCard c).filter fun s => (s : Set ℕ).Pairwise Nat.Coprime

noncomputable def families (c n d : ℕ) := by
  classical
  exact (blocks c n).powerset.filter fun a : Finset (Finset ℕ) =>
    (a : Set (Finset ℕ)).Pairwise fun s t => (s ∩ t).card ≤ d

noncomputable def extremum (c n d : ℕ) := (families c n d).sup Finset.card

theorem main :
    (∀ c n d : ℕ,
      let r := d + 1
      let w := (window n).card
      (c ≤ r → extremum c n d = (blocks c n).card) ∧
      (r ≤ c →
        extremum c n d * c.choose r ≤ w.choose r ∧
        (blocks c n).card ≤ extremum c n d * c.choose r * (w - r).choose (c - r)) ∧
      (c ≤ primeCount n → primeCount n + 2 * n.sqrt + d < 2 * c →
        extremum c n d = 1)) ∧
    (∀ M : ℕ, 2 ≤ M → ∀ᶠ n : ℕ in atTop,
      let p := primeCount n
      M * 2 * n.sqrt < p ∧
      ∃ K : ℝ, (p : ℝ) / (p - 1 : ℝ) ≤ K ∧
        K ≤ (p : ℝ) / (p - 2 * (n.sqrt : ℝ)) ∧ K ≤ (M : ℝ) / (M - 1 : ℝ) ∧
        ∀ k : ℝ, 0 < k → (p < extremum p n ⌊(p : ℝ) / k⌋₊ ↔ k ≤ K)) := by
  sorry

end OMA.S_mo_221963_c2
