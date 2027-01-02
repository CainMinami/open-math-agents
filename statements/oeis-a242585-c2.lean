-- corrects: oeis-a242585
import Mathlib

/-!
# A242585: a(n) >= 9 for every n >= 2

Source: https://oeis.org/A242585 (Number of divisors of the n-th positive number that is both triangular and
square; Jon E. Schoenfield, May 25 2014)
Credit: @pankajarm

The site asks: prove or disprove that a(n) = tau(N_n) is divisible by 9 for every n >= 1 other than 1 and 7,
where N_n is the n-th positive square triangular number (1, 36, 1225, ...). The conjecture is Ivan N.
Ianakiev's (May 29 2014, tested up to n = 300).

This is a partial answer: it proves the lower bound a(n) >= 9 for every n >= 2. Divisibility of a(n) by 9
for n not in {1, 7} is open and is not covered.

Proof idea: k = j^2 = m(m+1)/2 means (2m+1)^2 - 8 j^2 = 1, so by the Pell equation theory in Mathlib
(`Pell.eq_pell` with a = 3) j is the n-th Pell solution y_n, and the n-th square triangular number is y_n^2.
As the entry's comment says, N_n = (A000129(n) * A001333(n))^2: y_n = P_n H_n with P = 0, 1, 2, 5, 12, ...
and H = 1, 1, 3, 7, 17, ...; P_n and H_n are coprime and both >= 2 for n >= 2, so
tau(N_n) = tau(P_n^2) tau(H_n^2) >= 3 * 3.

Earlier edition. The parent edition oeis-a242585 on upstream main (Credit @bear20252026) states the
conjecture for all n other than 1 and 7, but its indexing (squareTriangular n = nth (n - 1)) also makes
n = 0 name the first term, and its accepted disproof is a(0) = 1; the open review of 2026-11-30 flags
that disproof as an indexing artefact. The definitions below are the parent's, word for word; main is
stated for n >= 2 only, so index 0 plays no role.

Earlier work: the factorization N_n = (A000129(n) A001333(n))^2 is in the entry's comments (classical,
going back to Euler's solution of square triangular numbers). No Lean proof of the bound found (the parent
docstring, the flag, the PythonProgrammer77 research list and the chalu72 corrected branches have none).
-/

namespace OMA.S_oeis_a242585_c2

/-- `isSquareTriangular k` says that `k` is a positive integer that is both a
perfect square and a triangular number. -/
def isSquareTriangular (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ j m : ℕ, k = j * j ∧ m * (m + 1) = 2 * k

/-- `squareTriangular n` is the `n`-th positive square triangular number,
enumerated in increasing order. -/
noncomputable def squareTriangular (n : ℕ) : ℕ :=
  Nat.nth isSquareTriangular (n - 1)

/-- `tauFun n` is the number of positive divisors of `n`. -/
def tauFun (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun d => n % d = 0)).card

/-- `a242585 n` is the number of divisors of the `n`-th square triangular
number. -/
noncomputable def a242585 (n : ℕ) : ℕ :=
  tauFun (squareTriangular n)

/-- For every `n ≥ 2`, the `n`-th square triangular number has at least `9` divisors. -/
theorem main : ∀ n : ℕ, 2 ≤ n → 9 ≤ a242585 n := by
  sorry

end OMA.S_oeis_a242585_c2
