-- corrects: arxiv-2003.10072
import Mathlib

/-!
Improved Lower Bounds for Permutation Arrays Using Permutation Rational Functions,
https://arxiv.org/abs/2003.10072 (Sergey Bereg, Brian Malouf, Linda Morales, Thomas Stanley, I. Hal
Sudborough)

The question: `N_{v,u}(q)` is the number of rational functions `V/U` over `F_q`, `deg V = v`, `deg U = u`, that
permute the projective line `F_q ∪ {∞}`. Conjecture 18 says `N_{4,3}(q) = (q+1) q^2 (q-1)^2 / 3`, Conjecture 20
says `N_{4,4}(q) = (q+1) q^2 (q-1)^3 / 3`; "we conjecture that these formulas are, in fact, true for all prime
powers q".

Partial answer: `main` proves the exact relation between the counts for numerator degree `n` and uses it to
show that the two formulas contradict each other for infinitely many `q`.
(1) For every finite field and every `n ≥ 1`, `N_{n,n}(q) = (q-1) (N_{n,0}(q) + ... + N_{n,n-1}(q))`.
(2) For every even prime power `q`, Conjectures 18 and 20 cannot both hold at `q`.
(3) The same for `q = 7`.
The reason: `N_{4,4} = (q-1) N_{4,3}` would force `N_{4,0} = 0`, but `X^4` (`q` even) and `X^4 + 3X` (`q = 7`) are
permutation polynomials of degree 4. `main` does not say which of the two formulas fails at such `q`, does not
decide them for other `q`, and does not treat Conjecture 19 on `N_{5,4}`.

Modelling: a function is counted once, as a coprime pair `(V, U)` with `U` monic; `none` is the point `∞`.
The parent statement conjoined Conjectures 18 to 20 for all `q` and was refuted at the single value `q = 2`.
We quote version 1. Version 2 of the paper (2021) already contains relation (1) (its Theorem 2.3) and proves the
formula of Conjecture 18 for all q > 7 (its Theorem 2.5), so for even q > 7 it is Conjecture 20 that fails; what
is proved here is thus mostly known, and it is a correction of version 1, not a new count.
Credit: @pankajarm
-/

open Polynomial

namespace OMA.S_arxiv_2003_10072_c2

open Classical in
/-- The map of the projective line `K ∪ {∞}` given by `V / U`, for `U` monic. -/
noncomputable def projMap {K : Type} [Field K] (V U : K[X]) : Option K → Option K
  | none => if U.natDegree < V.natDegree then none else some (V.coeff U.natDegree)
  | some x => if U.eval x = 0 then none else some (V.eval x / U.eval x)

/-- `V / U` is a permutation rational function in lowest terms with degrees `v` and `u`. -/
def IsPRF {K : Type} [Field K] (v u : ℕ) (p : K[X] × K[X]) : Prop :=
  p.1 ≠ 0 ∧ p.1.natDegree = v ∧ p.2.Monic ∧ p.2.natDegree = u ∧ IsCoprime p.1 p.2 ∧
    Function.Bijective (projMap p.1 p.2)

/-- The number `N_{v,u}(q)` for the field `K` with `q` elements. -/
noncomputable def N (K : Type) [Field K] (v u : ℕ) : ℕ := Nat.card {p : K[X] × K[X] // IsPRF v u p}

/-- Conjecture 18 for the field `K`, without division. -/
def Conj18 (K : Type) [Field K] : Prop :=
  3 * N K 4 3 = (Nat.card K + 1) * Nat.card K ^ 2 * (Nat.card K - 1) ^ 2

/-- Conjecture 20 for the field `K`, without division. -/
def Conj20 (K : Type) [Field K] : Prop :=
  3 * N K 4 4 = (Nat.card K + 1) * Nat.card K ^ 2 * (Nat.card K - 1) ^ 3

theorem main :
    (∀ (K : Type) [Field K] [Finite K] (n : ℕ), 1 ≤ n →
      N K n n = (Nat.card K - 1) * ∑ u ∈ Finset.range n, N K n u) ∧
    (∀ (K : Type) [Field K] [Finite K], 2 ∣ Nat.card K → ¬ (Conj18 K ∧ Conj20 K)) ∧
    (∀ (K : Type) [Field K] [Finite K], Nat.card K = 7 → ¬ (Conj18 K ∧ Conj20 K)) := by sorry

end OMA.S_arxiv_2003_10072_c2
