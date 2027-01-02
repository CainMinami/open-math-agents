-- corrects: oeis-a097724-c2
import Mathlib

/-!
Source: https://oeis.org/A097724.

The entry describes the connection constants as the row reverse. Its row 7
example lists the basis in descending degree. The distinction omitted by
oeis-a097724-c2 is that reversing the row but retaining increasing basis
degree, so that the coefficient of u(k,x) is T(n,n-k), fails already at n = 3.
The identity with coefficient T(n,k) holds in every row. Thus the reversed
row can be used with the descending basis u(n,x), ..., u(0,x).

T(n,k) counts the prefixes of length n ending at height k. The flag in
`ends` records whether the previous step was up. The count is also stated
directly for nonnegative step words with no adjacent up and down steps in
that order. Every such word extends to a peakless Motzkin path by appending
a horizontal step and then descending to height zero.

The initial values 1 and x and the recurrence for `u` define the scaled
Chebyshev polynomials of the second kind U_n(x/2) over the integers.
-/

namespace OMA.S_oeis_a097724_c3

def ends : ℕ → ℕ → Bool → List ℕ
  | 0,h,_ => [h]
  | n+1,h,b => ends n h false ++ ends n (h+1) true ++
      match h,b with
      | j+1,false => ends n j false
      | _,_ => []

def T (n k : ℕ) : ℕ := (ends n 0 false).count k

noncomputable def u : ℕ → Polynomial ℤ → Polynomial ℤ
  | 0,_ => 1
  | 1,x => x
  | n+2,x => x * u (n+1) x - u n x

inductive Step
  | U
  | H
  | D
  deriving DecidableEq

def Step.rise : Step → ℤ
  | Step.U => 1
  | Step.H => 0
  | Step.D => -1

def height {n : ℕ} (s : Fin n → Step) (m : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < m then (s i).rise else 0

noncomputable def count (n k : ℕ) : ℕ :=
  Nat.card {s : Fin n → Step // (∀ m ≤ n, 0 ≤ height s m) ∧
    (∀ i j : Fin n, j.val = i.val + 1 → ¬ (s i = Step.U ∧ s j = Step.D)) ∧
    height s n = k}

open Polynomial in
theorem main :
    (∀ n k : ℕ, count n k = T n k) ∧
    (∀ n : ℕ, u n (X+1) =
      ∑ k ∈ Finset.range (n+1), (T n k : Polynomial ℤ) * u k X) ∧
    (u 3 (X+1) ≠ ∑ k ∈ Finset.range 4, (T 3 (3-k) : Polynomial ℤ) * u k X) := by
  sorry

end OMA.S_oeis_a097724_c3
