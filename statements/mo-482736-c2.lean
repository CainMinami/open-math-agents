-- corrects: mo-482736
import Mathlib

/-!
# Density of Pisot polynomials in every degree

Source: https://mathoverflow.net/questions/482736 (asked by ericf on 2024-11-18).
Credit: @pankajarm

## The problem text on Left to Solve, word for word

> Determine, for each degree $n$, the probability $p_n$ that a random monic integer polynomial of degree $n$ is a Pisot polynomial.
>
> **Definitions.**
> - A *Pisot polynomial* is $P(x)=x^n+a_{n-1}x^{n-1}+\dots+a_0$ with $a_i\in\mathbb Z$, having a real root $x_1>1$ with all other roots satisfying $|x_i|<1$. (The source writes the last coefficient as $a_1$.)
> - *Probability:* choose $(a_0,\dots,a_{n-1})$ uniformly among integer vectors with $|a_i|<M$, and let $p_n=\lim_{M\to\infty}\Pr[P\text{ is Pisot}]$, if this limit exists.
>
> **What counts as a solution:** a proof that $p_n$ exists together with its value (or a formula, e.g. as a volume), for general $n$ or for specific $n\ge3$.
>
> **Known (from the source).**
> - Numerically $p_2\approx0.25$, $p_3\approx0.21$, $p_{10}\approx0.006$.
> - The case $n=2$ is straightforward; larger $n$ gets messy.
>
> **Side question.** If $x_1$ is the dominant root, then $\{x_1^k\}\to0$ rapidly, where $\{\cdot\}$ is the fractional part (more precisely, the distance from $x_1^k$ to the nearest integer tends to $0$). Is there a proof of this that does not use Newton's identities?

## The flag on the parent

The parent is flagged in content/community_review.json (2026-12-27, issue 201979, reporter
CydeWeys, confirmed by jswiergo and mradon1337). Its reason, word for word:

> Community review (issue 201979): Confirmed https://mathoverflow.net/questions/482736 via web search (including the posted answer addressing general degree `n` via Hurwitz's theorem). - **Source quote:** 'Numerically, for n=2 the probability is about p ≈ 0.25, for n=3 we get p ≈ 0.21 and for n=10 we get p ≈ 0.006. The proof for n=2 is straightforward but seems to get messy for larger n.' - **Lean statement (`OMA.S_mo_482736.main`):** Defines `IsPisot2 a b` only for monic quadratics `x^2 + a x + b` and proves the box density limit `1 / 4`, omitting all higher degrees `n ≥ 3`. Statement: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-482736.lean Proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-482736.lean

This edition states every degree `n ≥ 2`.

## What is stated

The degree is written `n = m + 1`, so `m ≥ 1` means `n ≥ 2`. For a coefficient vector
`a = (a_0, ..., a_m)` in `ℤ^(m+1)` the polynomial is `P_a(z) = z^(m+1) + a_m z^m + ... + a_1 z + a_0`.

* `IsPisot m a`: `P_a` has a real root `x₁ > 1`, and its other `m` complex roots, counted with
  multiplicity, have modulus less than 1. This is written as the factorisation
  `P_a(z) = (z - x₁) (z - x₂) ... (z - x_(m+1))` for every complex `z`, with `x₁` real, `1 < x₁`
  and `‖x_i‖ < 1` for the others.
* `pisotRatio m M`: the number of `a` with `|a_k| < M` for every `k` and `IsPisot m a`, divided by
  the number `(2M - 1)^(m+1)` of all such `a`. This is `Pr[P is Pisot]` of the problem text.
* `RootsInDisk m u`, for a real vector `u = (u_0, ..., u_m)`: `u_m ≠ 0` and all `m` complex roots
  of `u_m z^m + ... + u_1 z + u_0`, counted with multiplicity, lie in the open unit disk.
* `diskProb m`: the probability that `RootsInDisk m U` holds when `U_0, ..., U_m` are independent
  and uniform on `[-1, 1]`, written as the volume of those `u` in the cube `[-1, 1]^(m+1)` divided
  by the volume `2^(m+1)` of the cube. This is the probability that Marcus M's answer describes;
  his answer calls it `p_m`, for the random polynomial `f_m`. In this file `p_n` always means the
  site's probability for degree `n`, and Marcus M's probability is always written `diskProb`.

`main` states:

1. for every `m ≥ 1`, that is every degree `n ≥ 2`, `pisotRatio m M` tends to `diskProb m / 2` as
   `M → ∞`; so `p_n` exists and is half the probability that a random real polynomial of degree
   `n - 1` with independent coefficients uniform on `[-1, 1]` has all its roots in the open unit
   disk;
2. `diskProb 1 = 1/2` and `diskProb 2 = 7/24`;
3. `pisotRatio 2 M` tends to `7/48` (so `p_3 = 7/48 ≈ 0.1458`).

Clauses 1 and 2 give `p_2 = 1/4`, the value the parent proves, as a check of the formula.

## Reading choices

* The box is the one of the problem text and of the parent: every coefficient independently an
  integer with `|a_i| < M`, so `(2M - 1)^n` vectors, and the limit is taken over natural `M`.
  The asker's comment 1257184 and Marcus M's answer use `[-M, M]` instead; the limit is the same.
* Pisot is the definition of the problem text: no irreducibility is asked for (as in the parent),
  roots are counted with multiplicity (so `x₁` is a simple root), and the other roots are complex
  numbers of modulus less than 1. The factorisation is an identity of values at every complex
  `z`, which is the same as an identity of polynomials.
* The coefficients are indexed `a_0, ..., a_(n-1)` from the constant term up; the problem text
  notes that the source writes the last coefficient as `a_1`.
* `diskProb` asks for the open unit disk and a nonzero leading coefficient. The vectors with
  `u_m = 0` or with a root on the unit circle form a set of volume zero, so the closed disk or
  dropping `u_m ≠ 0` would give the same number.
* The side question on fractional parts of `x₁^k` is not stated (see below).

## Credit, and a correction to the published sketch

The reduction to random real polynomials is Marcus M's. His answer 483105 (posted 2024-11-25,
"Here's a quick sketch") takes `a_k` uniform among the integers in `[-M, M]`, writes
`P = f_(n-1,M) + z^n` with `f_(n-1,M) = a_0 + a_1 z + ... + a_(n-1) z^(n-1)`, shows by Rouché's
theorem that `P` and `f_(n-1,M)` have the same number of roots in the unit disk with probability
tending to 1, notes that `P` has a real root near `-a_(n-1)`, and couples `a_j` with `M U_j`
rounded (Hurwitz's theorem). Combining these, the sketch says that with high probability `P` is
Pisot if and only if `f_(n-1,M)` has all of its roots in the unit disk, so that the probability
tends to the probability that `U_0 + U_1 z + ... + U_(n-1) z^(n-1)` has all its roots in the unit
disk, which is `diskProb (n-1)`.

One sign needs care in that combining step. The real root near `-a_(n-1)` is greater than 1
only when `a_(n-1) < 0`; when `a_(n-1) > 0` it is below `-1`, and `P` is not Pisot even though
`f_(n-1,M)` has all its roots in the disk. The map `a ↦ -a` keeps the box and the roots of
`f_(n-1,M)` and changes the sign of `a_(n-1)`, so half of the limit probability is Pisot:
the limit is `diskProb (n-1) / 2`, which is clause 1. For `n = 2` this gives `p_2 = 1/4`, the
asker's numerical value and the value the parent proves, while `diskProb 1 = 1/2`; for `n = 3` it
gives `p_3 = 7/48`, while `diskProb 2 = 7/24`. The asker's numerical `p_3 ≈ 0.21` matches neither.
An exact count at `M = 40` gives 70,798 Pisot cubics among 493,039, that is 0.1436, and a Monte
Carlo run at `M = 10^6` with 400,000 samples gave 0.1455.

## How the proof goes

The proof is ours. It uses no Rouché theorem, argument principle, continuity of roots or count of
lattice points in a region. Put `u = a/M` and `g_u(z) = u_0 + ... + u_m z^m`, so that
`P_a = z^(m+1) + M g_u`, and let `N` be the set of `u` in the cube `[-1, 1]^(m+1)` with `u_m < 0`
and `RootsInDisk m u`.

* The count is a volume. The cubes of side `1/M` with lowest corner `a/M`, over the Pisot vectors
  `a` in the box, are disjoint, so their union has the volume (number of these `a`) `/ M^(m+1)`.
  A point `u` lies in the union exactly when the vector of the `⌊M u_k⌋` is in the box and Pisot.
  By the next three items this holds, for almost every `u`, for all large `M` if `u` is in `N`,
  and for no large `M` if it is not. By dominated convergence the volume of the union tends to the
  volume of `N`. The swap `u ↦ -u` shows that `N` has half the volume of the set in `diskProb`.
* If `a/M → u` and `u` is in `N`, then `P_a` is Pisot for all large `M`. First `g_u(1) < 0`,
  because `u_m < 0` and `g_u` has no real root `≥ 1`. So `P_a(1) < 0` for large `M`, and `P_a` has
  a real root `θ > 1` by the intermediate value theorem. Roots of `P_a` of modulus at least 1 tend
  to infinity with `M`, since a bounded subsequence would give `g_u` a root outside the open disk.
  Suppose that for infinitely many `M` there is a second root `ρ` of modulus at least 1. Then
  `P_a(z) / M = (θ ρ / M) (z/θ - 1) (z/ρ - 1) S(z)` with `S` monic of degree `m - 1`, so
  `(θ ρ / M) S(z)` tends to `g_u(z)` for every `z`. The `m`-th finite difference of the left side
  is 0 for every `M`, and that of `g_u` is `m! u_m ≠ 0`, a contradiction.
* If `a/M → u`, where `u_m ≠ 0` and `g_u` has no root on the unit circle, and `P_a` is Pisot for
  infinitely many `M`, then `u` satisfies `u_m < 0` and `RootsInDisk m u`. The lists of the `m`
  small roots have a convergent subsequence with limits `y_i`, `|y_i| ≤ 1`. Along it
  `(z - x₁) / M` tends to a number `c` that does not depend on `z`, and
  `g_u(z) = c (z - y_1) ... (z - y_m)`. The leading coefficient gives `c = u_m`, and `x₁ > 1`
  gives `c ≤ 0`. No `y_i` lies on the unit circle, so `|y_i| < 1` for every `i`.
* The `u` for which `g_u` has a root `z` on the unit circle have volume zero. Fix `u_1, ..., u_m`
  with `u_m ≠ 0`. The coefficients are real, so the conjugate `1/z` is a root too, and `z` is a
  root of `Σ u_k (z^(m+k) - z^(m-k))`, a nonzero polynomial that does not contain `u_0`. This
  leaves finitely many `z`, and so finitely many `u_0`.
* For `m = 2`, the roots of `u_2 z^2 + u_1 z + u_0` with `u_2 < 0` lie in the open disk exactly
  when `|u_0| < -u_2` and `|u_1| < -u_2 - u_0` (Schur and Cohn), and the volume of that set in the
  cube is `7/6`. The degree-2 criterion is already in public Lean: in PaperLib
  (google-deepmind/formal-papers, commit 8391c739c568),
  `Polynomial.forall_norm_lt_one_of_pos_quadratic_iff`
  (PaperLib/Analysis/Complex/UnitDiskStability.lean) states it for a positive leading
  coefficient, and `Polynomial.schurCohn_deg2_iff` (PaperLib/Algebra/Polynomial/SchurCohn.lean)
  for monic polynomials. The proof here uses its own helper `disk_two_iff` and claims no
  priority for it. So `diskProb 2 = 2 · (7/6) / 8 = 7/24`, and `p_3 = (7/6)/8 = 7/48`. For `m = 1`
  the set is `|u_0| < -u_1`, of area 1, so `diskProb 1 = 1/2`.

The Lean proof is written with Codex.

## Earlier work

* Marcus M's answer, credited above; his comment 1258141 adds that each `U_k` is uniform on
  `[-1, 1]`. The page has no other answer. The question's comments (Fedor Petrov, Gerry Myerson,
  ericf) are about the side question and the box; in comment 1257184 ericf says that the
  coefficients are chosen from `[-M, M]`.
* The parent, `statements/mo-482736.lean`, states only degree 2 (limit `1/4`). It was added by
  pull request 127983 (pankajarm, merged 2026-12-02). Its first merged proof, the one on upstream
  main now, is from pull request 206390 (faddat, merged 2026-12-06). Review issue 201979 (CydeWeys,
  closed), with confirmations by jswiergo and mradon1337, says that only `n = 2` is stated. Open
  pull requests 212512 (PhantasticUniverse) and 236365 (mrmario2202) prove the parent statement
  only.
* Related counts of integer polynomials and volumes of real ones, none of which states this
  density: Dubickas and Sha, arXiv 1407.2789 (dominant polynomials, with a simple root of largest
  modulus); Bertók, Hajdu and Pethő, arXiv 1611.08128 (the probability of a given signature for
  coefficients bounded by `B`, building on earlier results of Akiyama and Pethő); Kirschenhofer
  and Weitzer, arXiv 1405.1530 (volumes of the sets of contractive real polynomials with a given
  number of complex roots).

## Not stated here

* The side question: why the distance from `x₁^k` to the nearest integer tends to 0, without
  Newton's identities.
* How `p_n` decays as `n → ∞`. The Eneström–Kakeya theorem, which Marcus M uses for a lower
  bound, gives `p_n ≥ 2^(-n) / n!` for the site's `p_n`: the coefficients `0 < U_0 < ... < U_(n-1)`
  or their negatives give all roots in the disk, and clause 1 halves `diskProb (n-1)`. Marcus M
  writes that bound for his own probability with `n + 1` coefficients, where the same argument
  gives `2^(-n) / (n+1)!`.
* Closed values of `p_n` for `n ≥ 4`; clause 1 gives them as volumes.
-/

namespace OMA.S_mo_482736_c2

open Filter Topology MeasureTheory

/-- `IsPisot m a`: the monic polynomial `z^(m+1) + a_m z^m + ... + a_1 z + a_0` with integer
coefficients has a real root `x₁ > 1`, and its other `m` complex roots `x i`, counted with
multiplicity, have modulus less than 1. -/
def IsPisot (m : ℕ) (a : Fin (m + 1) → ℤ) : Prop :=
  ∃ (x₁ : ℝ) (x : Fin m → ℂ), 1 < x₁ ∧ (∀ i, ‖x i‖ < 1) ∧
    ∀ z : ℂ, z ^ (m + 1) + ∑ k : Fin (m + 1), (a k : ℂ) * z ^ (k : ℕ) =
      (z - (x₁ : ℂ)) * ∏ i, (z - x i)

/-- The proportion of Pisot polynomials among the `(2M - 1)^(m+1)` coefficient vectors
`a ∈ ℤ^(m+1)` with `|a_k| < M` for every `k`. -/
noncomputable def pisotRatio (m M : ℕ) : ℝ :=
  (Set.ncard {a : Fin (m + 1) → ℤ | (∀ k, |a k| < (M : ℤ)) ∧ IsPisot m a} : ℝ) /
    (2 * (M : ℝ) - 1) ^ (m + 1)

/-- `RootsInDisk m u`: the real polynomial `u_m z^m + ... + u_1 z + u_0` has a nonzero leading
coefficient `u_m`, and all its `m` complex roots `x i`, counted with multiplicity, lie in the open
unit disk. -/
def RootsInDisk (m : ℕ) (u : Fin (m + 1) → ℝ) : Prop :=
  u (Fin.last m) ≠ 0 ∧ ∃ x : Fin m → ℂ, (∀ i, ‖x i‖ < 1) ∧
    ∀ z : ℂ, ∑ k : Fin (m + 1), (u k : ℂ) * z ^ (k : ℕ) =
      (u (Fin.last m) : ℂ) * ∏ i, (z - x i)

/-- Marcus M's probability: for `U_0, ..., U_m` independent and uniform on `[-1, 1]`, the
probability that `U_m z^m + ... + U_1 z + U_0` has all its roots in the open unit disk, written as
the volume of those coefficient vectors in the cube `[-1, 1]^(m+1)` divided by the volume
`2^(m+1)` of the cube. -/
noncomputable def diskProb (m : ℕ) : ℝ :=
  (volume {u : Fin (m + 1) → ℝ | (∀ k, u k ∈ Set.Icc (-1 : ℝ) 1) ∧ RootsInDisk m u}).toReal /
    2 ^ (m + 1)

theorem main :
    (∀ m : ℕ, 1 ≤ m → Tendsto (pisotRatio m) atTop (𝓝 (diskProb m / 2))) ∧
      diskProb 1 = 1 / 2 ∧ diskProb 2 = 7 / 24 ∧
      Tendsto (pisotRatio 2) atTop (𝓝 (7 / 48)) := by
  sorry

end OMA.S_mo_482736_c2
