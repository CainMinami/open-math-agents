-- corrects: oeis-a007484
import Mathlib

/-!
# A007484: 8*A007484(n) = A007482(n+2) + A007483(n+1) via the combinatorial definition of A007482

Source: https://oeis.org/A007484 and https://oeis.org/A007482
Credit: @JeremyDevs (parent statement oeis-a007484), @yhay81 (corrected edition).

The parent statement oeis-a007484 defined A007482 (`b`) directly by the linear recurrence
`b (n + 2) = 3 * b (n + 1) + 2 * b n` rather than by its combinatorial OEIS definition, reducing
Creighton Dement's identity 8*A007484(n) = A007482(n+2) + A007483(n+1) (Apr 15 2005) to a
4-line two-step induction on three identical recurrences.

This corrected edition defines A007482 (`b n`) directly from its OEIS name: the number of
subsequences (subsets) of {1, ..., 2n} in which every odd number has an even neighbor in the
subset (k - 1 ∈ S ∨ k + 1 ∈ S), and states that for every `n : ℕ`:
8 * a n = b (n + 2) + c (n + 1).

Not covered: generating-function formulations of A007484, A007482, and A007483.
-/

namespace OMA.S_oeis_a007484_c2

/-- A007484: a(0) = 2, a(1) = 7, a(n) = 3*a(n-1) + 2*a(n-2). -/
def a : ℕ → ℕ
  | 0 => 2
  | 1 => 7
  | n + 2 => 3 * a (n + 1) + 2 * a n

/-- A subset S ⊆ {1, ..., 2n} is valid for A007482 if every odd element has an even neighbor
in S. -/
def validSubsets (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 (2 * n)).powerset.filter fun S =>
    ∀ k ∈ S, k % 2 = 1 → k - 1 ∈ S ∨ k + 1 ∈ S

/-- A007482: number of subsets of {1, ..., 2n} in which every odd number has an even neighbor. -/
def b (n : ℕ) : ℕ := (validSubsets n).card

/-- A007483: c(0) = 1, c(1) = 5, c(n) = 3*c(n-1) + 2*c(n-2). -/
def c : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | n + 2 => 3 * c (n + 1) + 2 * c n

/-- For every `n`, 8*A007484(n) = A007482(n+2) + A007483(n+1). -/
theorem main : ∀ n : ℕ, 8 * a n = b (n + 2) + c (n + 1) := by
  sorry

end OMA.S_oeis_a007484_c2
