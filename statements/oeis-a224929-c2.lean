-- corrects: oeis-a224929
import Mathlib

/-!
# OEIS A224929
https://oeis.org/A224929

The May 2014 comment lists primes that "have not appeared". Its conjecture
restricts the digits of the target but imposes no condition on digit pairs.
The Mathematica program tests every overlapping pair in the concatenation.
After the seeds 2, 3, it takes the least unused prime passing all tests.
We record finite histories in chronological order.
-/

namespace OMA.S_oeis_a224929_c2

def decimal (n : ℕ) : List ℕ := (Nat.digits 10 n).reverse

def allowed (d : ℕ) : Prop := d ∈ [1, 3, 7, 9]

def fits (p q : ℕ) : Prop :=
  let digits := decimal p ++ decimal q
  q.Prime ∧ (p * 10 ^ (decimal q).length + q).Prime ∧
    (∀ d ∈ digits, allowed d) ∧
    ∀ (left : List ℕ) (a b : ℕ) (right : List ℕ),
      digits = left ++ (a :: b :: right) → (10 * a + b).Prime

inductive Prefix : List ℕ → Prop where
  | start : Prefix [2, 3]
  | extend {xs : List ℕ} {p q : ℕ} :
      Prefix (xs ++ [p]) →
      IsLeast {r : ℕ | r ∉ xs ++ [p] ∧ fits p r} q →
      Prefix (xs ++ [p] ++ [q])

theorem main : ∀ q : ℕ, q.Prime → q % 3 = 1 →
    (∀ d ∈ decimal q, allowed d) →
    ∃ xs : List ℕ, Prefix xs ∧ q ∈ xs := by sorry

end OMA.S_oeis_a224929_c2
