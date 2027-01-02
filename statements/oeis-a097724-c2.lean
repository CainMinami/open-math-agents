-- corrects: oeis-a097724
import Mathlib

/-!
# A097724: left factors of Motzkin paths without peaks, counted by length and endpoint height

Source: https://oeis.org/A097724
Credit: @pankajarm

The entry. A097724, Triangle read by rows: T(n,k) is the number of left factors of Motzkin paths
without peaks, having length n and endpoint height k. Data 1, 1, 1, 1, 2, 1, 2, 3, 3, 1, ...
Conjecture (Peter Bala, Jun 26 2025): the row-reversed triangle gives the connection constants
expressing u(n, x+1) in the basis u(k, x), where u(n, x) = U(n, x/2).

Earlier edition. The parent oeis-a097724 (its statement and proof are on the upstream default
branch; the open-PR list names PR 45830 by VestigeClub for this id) defines T(n,k) through its
own endpoint list `ends` (below, word for word) and proves Bala's identity. The source clause it
leaves out is the count itself: that T(n,k) is the number of left factors of peakless Motzkin
paths of length n ending at height k. The first conjunct below supplies it; the second is the
parent's statement word for word; only the first is new.

What is stated. A path of length n is a word `s : Fin n → Step` in the steps U = (1,1),
H = (1,0), D = (1,-1). `height s m` is the height after the first m steps (from height 0). The
word is a left factor of a Motzkin path when no height is negative; it has no peak when no U is
directly followed by a D. `count n k` is the number of such words of length n ending at height
k. (1) `count n k = T n k` for all n, k (both are 0 for k > n; the empty word gives
`count 0 0 = 1`). (2) The parent's polynomial identity.
-/

namespace OMA.S_oeis_a097724_c2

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
  | n+2,x => x*u (n+1) x - u n x

/-- The three Motzkin steps: up (1,1), horizontal (1,0), down (1,-1). -/
inductive Step
  | U
  | H
  | D
  deriving DecidableEq

/-- The height change of a step. -/
def Step.rise : Step → ℤ
  | Step.U => 1
  | Step.H => 0
  | Step.D => -1

/-- The height after the first `m` steps of the word `s`, starting from height 0. -/
def height {n : ℕ} (s : Fin n → Step) (m : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < m then (s i).rise else 0

/-- The number of words of `n` steps that never go below height 0, have no peak (no U directly
followed by D) and end at height `k`. -/
noncomputable def count (n k : ℕ) : ℕ :=
  Nat.card {s : Fin n → Step // (∀ m ≤ n, 0 ≤ height s m) ∧
    (∀ i j : Fin n, j.val = i.val + 1 → ¬ (s i = Step.U ∧ s j = Step.D)) ∧
    height s n = k}

open Polynomial in
theorem main :
    (∀ n k : ℕ, count n k = T n k) ∧
    (∀ n : ℕ, u n (X+1) = ∑ k ∈ Finset.range (n+1), (T n k : Polynomial ℤ) * u k X) := by
  sorry

end OMA.S_oeis_a097724_c2
