-- corrects: arxiv-1803.08472
import Mathlib

/-!
# Truncated Ehrhart-like polynomials of root system chip-firing: positivity in types A1 and A2 and for direct sums

Source: https://arxiv.org/abs/1803.08472 (Sam Hopkins and Alexander Postnikov, March 2018)
Credit: @pankajarm

## The question
Conjecture of Galashin, Hopkins, McConville and Postnikov, restated in the paper: "For all good k both L^sym_λ(k)
and L^tr_λ(k) are given by polynomials in k with nonnegative integer coefficients." Here L^tr_λ(k) is the number of
weights whose stabilization under the truncated interval-firing process is η^k(λ). The paper proves the symmetric
half and leaves the truncated half open.

## What is stated
This is a PARTIAL result: the truncated half for the root systems of type A1 and A2 and, from these, for their direct
sums. The five clauses are
1. in type A2, for every weight λ and every k ≥ 0, L^tr_λ(k) = 1 + m k, where m is the number of positive roots α with
   ⟨λ, α^∨⟩ equal to 0 or 1, with an additional summand 3k² exactly when m = 3;
2. hence the positivity conjecture (a polynomial in k with coefficients in ℕ, for every weight) for A2;
3. in type A1, L^tr_λ(k) = k + 1 if λ is 0 or 1, and L^tr_λ(k) = 1 otherwise;
4. hence the positivity conjecture for A1;
5. for any two systems of positive roots, the function of the direct sum is the product of the two functions, so
   positivity passes to direct sums (the paper only looks at irreducible systems).

Conventions: a step adds a positive root α to μ when ⟨μ, α^∨⟩ + 1 is in {-k+1, ..., k}, as in the paper. A weight is counted
when η^k(λ) is reachable from it and no step is possible from η^k(λ); by the confluence theorem of Galashin, Hopkins,
McConville and Postnikov this is the stabilization, a fact that the statement does not need. The vector w_λ(ρ) in
η(λ) = λ + w_λ(ρ) is written as half the sum of the positive roots α with the sign of ⟨λ, α^∨⟩ (sign + for 0), which is the
standard description for the shortest w_λ. The structure PositiveRoots only records the data that the process
uses and does not contain the root system axioms, so clause 5 holds for all such data. The parameter k is a single number.
Not covered: every irreducible root system other than A1 and A2, and parameters that differ on different root lengths.

## How it is settled
The process is followed backwards from the stable weight η^k(λ). Write a weight as η^k(λ) - i α₁ - j α₂. Depending on
which of the three pairings of λ are 0 or 1, the set of pairs (i, j) that lead to η^k(λ) is the lattice hexagon
i, j ≤ 2k, |i - j| ≤ k with 3k² + 3k + 1 points, a union of two segments meeting in a point, one segment, or one point. It is
checked that backward steps never leave this set and that every point other than (0, 0) has a forward step inside it.
For direct sums, steps, stable weights and η are all computed in each factor separately.

## Earlier work
The values in type A2 agree with the formula suggested in the last section of the paper, which is false in general (the
smallest counterexample there is G2) and for which the authors' computer search reports no counterexample in types A1
and A2. The cases here are elementary; no written proof of them was looked up beyond this paper.
The parent statement for this id is Example 2.8 of the paper, a computation with one lattice triangle, and does not
mention the polynomials. This was reported in review issue 197052 by CydeWeys and confirmed by mradon1337 and jswiergo.
-/

namespace OMA.S_arxiv_1803_08472_c2

/-- The data of a root system that the interval-firing process uses: the weight lattice `Λ`, a
finite set `ι` of names for the positive roots, each positive root as a weight, and the pairing of
a weight with each positive coroot. -/
structure PositiveRoots (Λ : Type) where
  /-- names of the positive roots -/
  ι : Type
  /-- there are finitely many positive roots -/
  fin : Fintype ι
  /-- the positive roots -/
  root : ι → Λ
  /-- the pairing of a weight with the coroot of a positive root -/
  pair : ι → Λ → ℤ

/-- One step of the truncated interval-firing process with parameter `k`: add a positive root `α`
to the weight `μ` when `⟨μ, α^∨⟩ + 1` lies in `{-k+1, ..., k}`. -/
def Fires {Λ : Type} [AddCommGroup Λ] (R : PositiveRoots Λ) (k : ℕ) (μ μ' : Λ) : Prop :=
  ∃ i, μ' = μ + R.root i ∧ -(k : ℤ) + 1 ≤ R.pair i μ + 1 ∧ R.pair i μ + 1 ≤ k

/-- `ν` is a stabilization of `μ`: it is reached from `μ` by finitely many steps, and no further
step is possible. -/
def Stabilizes {Λ : Type} [AddCommGroup Λ] (R : PositiveRoots Λ) (k : ℕ) (μ ν : Λ) : Prop :=
  Relation.ReflTransGen (Fires R k) μ ν ∧ ∀ ν', ¬ Fires R k ν ν'

/-- `ν` is the dilated weight `η^k(lam) = lam + k w(ρ)`, where `w` is the shortest Weyl group
element with `w⁻¹ lam` dominant. Twice `w(ρ)` is the sum of the positive roots `α`, taken with the
sign `+` when `⟨lam, α^∨⟩ ≥ 0` and with the sign `-` otherwise; the equation is doubled to stay in
the weight lattice. -/
def IsEta {Λ : Type} [AddCommGroup Λ] (R : PositiveRoots Λ) (k : ℕ) (lam ν : Λ) : Prop :=
  letI := R.fin
  (2 : ℤ) • ν = (2 : ℤ) • lam +
    (k : ℤ) • ∑ i, (if 0 ≤ R.pair i lam then (1 : ℤ) else -1) • R.root i

/-- The truncated Ehrhart-like function: the number of weights whose stabilization is
`η^k(lam)`. -/
noncomputable def L {Λ : Type} [AddCommGroup Λ] (R : PositiveRoots Λ) (lam : Λ) (k : ℕ) : ℕ :=
  Set.ncard {μ : Λ | ∃ ν, IsEta R k lam ν ∧ Stabilizes R k μ ν}

/-- The positivity conjecture for `R`: for every weight, the truncated Ehrhart-like function is a
polynomial in `k` with nonnegative integer coefficients. -/
def TruncatedPositivity {Λ : Type} [AddCommGroup Λ] (R : PositiveRoots Λ) : Prop :=
  ∀ lam, ∃ p : Polynomial ℕ, ∀ k : ℕ, L R lam k = p.eval k

/-- Type `A₁`: the weight lattice is `ℤ` and the only positive root is `2`. -/
def A1 : PositiveRoots ℤ where
  ι := Unit
  fin := inferInstance
  root := fun _ => 2
  pair := fun _ m => m

/-- Type `A₂`: weights in the basis of the two fundamental weights. The positive roots are
`α₁ = (2, -1)`, `α₂ = (-1, 2)` and `α₁ + α₂ = (1, 1)`, and the pairings of `(a, b)` with their
coroots are `a`, `b` and `a + b`. -/
def A2 : PositiveRoots (ℤ × ℤ) where
  ι := Fin 3
  fin := inferInstance
  root := ![(2, -1), (-1, 2), (1, 1)]
  pair := ![fun m => m.1, fun m => m.2, fun m => m.1 + m.2]

/-- The orthogonal direct sum of two root systems. -/
def directSum {Λ M : Type} [AddCommGroup Λ] [AddCommGroup M] (R : PositiveRoots Λ)
    (S : PositiveRoots M) : PositiveRoots (Λ × M) where
  ι := R.ι ⊕ S.ι
  fin := letI := R.fin; letI := S.fin; inferInstance
  root := Sum.elim (fun i => (R.root i, 0)) (fun j => (0, S.root j))
  pair := Sum.elim (fun i m => R.pair i m.1) (fun j m => S.pair j m.2)

/-- The number of positive roots `α` of `A₂` with `⟨lam, α^∨⟩ ∈ {0, 1}`. -/
def flatRoots (lam : ℤ × ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin 3 => A2.pair i lam = 0 ∨ A2.pair i lam = 1).card

theorem main :
    (∀ (lam : ℤ × ℤ) (k : ℕ), L A2 lam k =
      1 + flatRoots lam * k + (if flatRoots lam = 3 then 3 * k ^ 2 else 0)) ∧
    TruncatedPositivity A2 ∧
    (∀ (lam : ℤ) (k : ℕ), L A1 lam k = if lam = 0 ∨ lam = 1 then k + 1 else 1) ∧
    TruncatedPositivity A1 ∧
    (∀ (Λ M : Type) [AddCommGroup Λ] [AddCommGroup M] (R : PositiveRoots Λ) (S : PositiveRoots M),
      (∀ (x : Λ) (y : M) (k : ℕ), L (directSum R S) (x, y) k = L R x k * L S y k) ∧
      (TruncatedPositivity R → TruncatedPositivity S → TruncatedPositivity (directSum R S))) := by
  sorry

end OMA.S_arxiv_1803_08472_c2
