-- corrects: mo-407245
import Mathlib

/-!
# mo-407245-c2: for n prime the forcing length exceeds n, by n pairwise orthogonal equipartitions

Source: https://mathoverflow.net/questions/407245
Credit: @pankajarm

## What the question asks

The site text reads: let `k, n` be positive integers and `S = {1, ..., kn}`. Determine the smallest
`l >= 3` such that for any partitions `P_1, ..., P_l` of `S`, each into `n` blocks of size `k`,
there exist `x, y` in `S` with `{x, y}` contained in a single block of at least half of the
partitions `P_i`. What counts as a solution: the exact value of `l` as a function of `k, n`, or
asymptotic bounds. The source adds that even an asymptotic bound is of interest and that replacing
`at least half` by any fixed constant fraction would also be acceptable.

## What the parent got wrong

`statements/mo-407245.lean` gives no value and no bound: it defines the threshold through
`hasOrthogonal k n 3` and `hasOrthogonal k n 4` and reduces the question to two finite tests whose
outcome it leaves unevaluated for general `k, n`, and it allows the list `P_1, ..., P_l` to repeat
the same partition (review issue 295327 by AlfredMelson, 2026-12-26 batch, and the open_review flag
of 2026-12-13). Under that repetition reading the question has already been classified: upstream
issue 195647 by bing2572770813-cell (opened 2026-12-05, closed 2026-12-19) gives the threshold as
`3` for `k > n`, `4` for `(k, n) = (2, 2)` and `(6, 6)`, and no forcing length at all otherwise,
arguing for every length `5` or more that the columns of a short orthogonal family may be repeated
as evenly as possible so that no pair meets in half of the list, and it reports that an independent
Lean proof of that classification compiles. The later issue 295327 by AlfredMelson makes the same
cycling point for four pairwise orthogonal partitions, each pair then meeting in at most
`ceil(l/4) < l/2` of them. So the repetition reading is settled and degenerate, and main therefore
takes the other, non-degenerate reading, in which `P_1, ..., P_l` are pairwise distinct partitions;
that reading is not covered by issue 195647.

## What main states

`Forces k n l` below is the property in the question for pairwise distinct partitions: for every
finite ground set `S` of `k * n` points and every family `f : Fin l -> S -> ℕ` of block labellings
with labels below `n`, every label class of size exactly `k` (so each `f i` is a partition of `S`
into `n` blocks of size `k`), and the `l` induced partitions pairwise different, there are two
distinct points lying in a common block of at least half of the `l` partitions (written
`l <= 2 * card`).

Main states: for every prime `n`, every `k` with `2 <= k <= n` and every `l` with `3 <= l <= n`,
`Forces k n l` is false. Hence for these `k, n` the smallest forcing length in the question, if it
exists at all, is at least `n + 1`.

The witness is explicit and is described here because main only asserts the negation: take
`S = Fin n x Fin k` (so `k * n` points) and, for the slope `m`, the labelling
`f m (x, t) = value of (x + m * t) in ZMod n`. Its label classes are the `n` lines of slope `-m`
in a grid of `k` columns over `ZMod n`, each with exactly `k` points, and for `m` not equal to `m'`
no two distinct points lie in a common block of both labellings, because `x - x' = m (t' - t)`
determines `m` once `t` is not `t'` (here `n` prime and `k <= n` make `t' - t` invertible) while
`t = t'` forces `x = x'`. So among any `l <= n` of these distinct partitions every pair of points
meets at most once, and `2 * 1 < 3 <= l`.

Scope: main proves the lower bound `l >= n + 1` for the forcing length when `n` is prime and
`2 <= k <= n`, by exhibiting `n` pairwise orthogonal equipartitions, and so also settles, for these
parameters, the existence of the orthogonal triples and quadruples that the parent statement leaves
as unevaluated tests. Main does NOT determine the exact value of `l`, gives no upper bound, proves
nothing for composite `n` or for `k > n`, and says nothing about the variant with a different
constant fraction in place of one half.

## Earlier work

The orthogonal family used is the classical net of parallel classes of lines in the affine plane
over `ZMod n` restricted to `k` of its columns (Bose's slope construction, equivalently the
parallel classes of a resolvable transversal design, or `n - 1` mutually orthogonal Latin squares of
order `n` for `n` prime); nothing here is new mathematics and only the Lean formalization is
claimed. Upstream issue 195647 by bing2572770813-cell (opened 2026-12-05, closed 2026-12-19) is
the earlier of the two upstream reviews: it classifies the threshold under
the repetition reading (`3` for `k > n`, `4` for `(2, 2)` and `(6, 6)`, none otherwise), gives the
cycling argument for every length `5` or more (repeat the columns of a short orthogonal family as
evenly as possible), and reports that an independent Lean proof of that classification compiles.
That classification also determines, for the parameters of main, the outcome of the
orthogonal-triple and orthogonal-quadruple tests that the parent statement leaves unevaluated, so
that part of what main settles is not new; it does not cover the pairwise-distinct reading or the
lower bound `l >= n + 1` that main proves. The same cycling remark, for four pairwise orthogonal
partitions, is made later by AlfredMelson in upstream issue 295327 (2026), which is the reason main
states the distinct-partition reading; main uses neither argument. The parent statement and the
merged proof of PR 6718 are by the upstream proof author. The MathOverflow question has no answer
giving a bound.
Public Lean searched before proving: google-deepmind/formal-papers, formal-papers-2026,
TauCetiProject/TauCeti, GurdjieffTrader/lean-aportes, primaryhosting/brockian-mathematics,
NOELOO6/lean-conjecture-proofs, mhogrefe/azurite, cslib-community/cslib-frontier, and
`search/code` with the claim words (equipartition, blocks, common block, partitions, orthogonal)
restricted to Lean; the three hits (`vltanh/lean4-information-theory` cells of an equipartition,
and two copies of a coarse-cell lemma in triangle-packing developments) are unrelated. No public
Lean proof of the statement of main was found.
-/

namespace OMA.S_mo_407245_c2

open Finset

/-- The property in the question, for pairwise distinct partitions: any `l` distinct partitions of
a `k * n` point set into `n` blocks of size `k` contain two distinct points that share a block in at
least half of them. -/
def Forces (k n l : ℕ) : Prop :=
  ∀ (S : Type) [Fintype S], Fintype.card S = k * n →
    ∀ f : Fin l → S → ℕ,
      (∀ i p, f i p < n) →
      (∀ i c, c < n → (univ.filter (fun p => f i p = c)).card = k) →
      (∀ i j, i ≠ j → ¬ (∀ p p' : S, (f i p = f i p') ↔ (f j p = f j p'))) →
      ∃ p p' : S, p ≠ p' ∧ l ≤ 2 * (univ.filter (fun i => f i p = f i p')).card

theorem main : ∀ (n k l : ℕ), Nat.Prime n → 2 ≤ k → k ≤ n → 3 ≤ l → l ≤ n →
    ¬ Forces k n l := by
  sorry

end OMA.S_mo_407245_c2
