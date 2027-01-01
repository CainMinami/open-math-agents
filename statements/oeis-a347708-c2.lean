-- corrects: oeis-a347708
import Mathlib

/-!
https://oeis.org/A347708

For fixed n, the product d of factors in odd positions uniquely encodes the
alternating product d / (n / d) = d² / n. We count these distinct keys.
The even-length keys are exactly the small divisors other than 1.
A072670 counts pairs for n+1, so we give both the corrected identity and
the exact scope of the printed conjecture.
-/
namespace OMA.S_oeis_a347708_c2

/-- Products in odd and even positions respectively. -/
def parts : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | x :: xs => (x * (parts xs).2, (parts xs).1)

/-- Weakly increasing factors starting at a lower bound. -/
def ordered : ℕ → List ℕ → Prop
  | _, [] => True
  | m, x :: xs => m ≤ x ∧ ordered x xs

noncomputable def keys (n : ℕ) (P : List ℕ → Prop) : Finset ℕ := by
  classical
  exact (Nat.divisors n).filter fun d =>
    ∃ l : List ℕ, ordered 2 l ∧ l.prod = n ∧ (parts l).1 = d ∧ P l

noncomputable def a (n : ℕ) := (keys n (fun l => l.length % 2 = 1)).card
noncomputable def A347460 (n : ℕ) := (keys n (fun _ => True)).card
def A038548 (n : ℕ) := ((Nat.divisors n).filter (fun d => d*d ≤ n)).card
def A072670 (n : ℕ) :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun p => p.1 ≤ p.2 ∧ p.1 * p.2 + p.1 + p.2 = n)).card

theorem main : ∀ n : ℕ, 1 < n →
    (a n : ℤ) = 1 + (A347460 n : ℤ) - (A038548 n : ℤ) ∧
    ((a n : ℤ) = 1 + (A347460 n : ℤ) - (A038548 n : ℤ) + (A072670 n : ℤ) ↔
      (n + 1).Prime) := by sorry

end OMA.S_oeis_a347708_c2
