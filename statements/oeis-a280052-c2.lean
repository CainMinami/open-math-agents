-- corrects: oeis-a280052
import Mathlib

/-!
# OEIS A280052 and A278743

https://oeis.org/A280052 and https://oeis.org/A278743

For every base at least two, the least eventual shift by a power of the
base exists (A278743), with a unique positive exponent (A280052).
The cutoff is allowed to depend on the base.

Starting with a dummy term zero, keep the last term and the column totals
of the terms so far. A new term is allowed exactly when every updated
column total stays below the base. This is carry-free addition for every
prefix. Taking the least eligible larger term gives the lexicographically
least sequence of positive integers, since a fresh high power always
extends a finite carry-free prefix.
-/

namespace OMA.S_oeis_a280052_c2

def digit (n x i : ℕ) : ℕ := x / n ^ i % n

noncomputable def st (n : ℕ) : ℕ → ℕ × (ℕ → ℕ)
  | 0 => (0, fun _ => 0)
  | k + 1 =>
    let a := st n k
    let x := sInf {x : ℕ | a.1 < x ∧ ∀ i, a.2 i + digit n x i < n}
    (x, fun i => a.2 i + digit n x i)

noncomputable def c (n k : ℕ) : ℕ := (st n k).1

def Recurs (n p b : ℕ) : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → c n (k + p) = c n k * n ^ b

noncomputable def ord (n : ℕ) : ℕ :=
  sInf {p : ℕ | 0 < p ∧ ∃ b : ℕ, Recurs n p b}

theorem main : ∀ n : ℕ, 2 ≤ n →
    0 < ord n ∧ ∃! b : ℕ, 0 < b ∧ Recurs n (ord n) b := by
  sorry

end OMA.S_oeis_a280052_c2
