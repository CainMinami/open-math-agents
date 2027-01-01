-- corrects: mo-360350
import Mathlib

/-!
# Algebraic analog of a geometric result: Serre's splitting theorem

Source: https://mathoverflow.net/questions/360350 (asked by Focus on 2020-05-14, edited 2020-05-15).
Credit: @pankajarm

## The question, word for word

> There is a famous topological result:
>
> > Let $X$ be a smooth manifold of dimension $n$, $E$ be a vector bundle of rank $k > n$, then $E$ contains a trivial line bundle.
>
> So, I guess that (enlightened by Hartshorne's Exercise 2.8.2):
>
> > Let $A$ be a ring (some more conditions are needed, say Noetherian, universally catenary,...) of Krull dimension $n$ and let $P$ be a projective module of rank $k > n$. Then there exists a split injection $A \hookrightarrow P$
>
> I wonder if there's a result similar to this one.

## What is stated

The guess is right, and Noetherian is the only extra condition needed. Let `A` be a commutative
Noetherian ring of finite Krull dimension `n` (Mathlib's `ringKrullDim A = n`), and let `P` be a
finitely generated projective `A`-module whose rank at every prime ideal of `A` is greater than `n`.
Then there are `A`-linear maps `i : A → P` and `r : P → A` such that `i` is injective and `r ∘ i` is
the identity. So `A` is a direct summand of `P`.

Scope decisions:

- The rank at a prime `p` is Mathlib's `Module.rankAtStalk P p`, the rank of the free module `P_p`
  over `A_p`. The question speaks of a module of rank `k > n`, that is, of constant rank `k`. This is
  the special case in which all these ranks equal `k`. The rank may vary here.
- `P` is finitely generated. The question does not say so, but it compares `P` with a vector bundle
  of finite rank.
- Universal catenarity, which the asker offers as a possible hypothesis, is not assumed.
- `ringKrullDim A = n` with `n` a natural number excludes the zero ring, whose dimension is `⊥`.
- `A` and `P` may live in different universes.

Not covered: the global question on schemes, which the asker raises in a comment; modules that are
not finitely generated; and whether the bound `k > n` is the best possible.

## How it is settled

This is a known theorem of Serre, and it was given on the question page (see below). Only the Lean
proof is new here. The argument is elementary, in the style of Eisenbud and Evans.

Write `P` as a direct summand of `A^N`, take generators `m_1, ..., m_k` of `P` with `k ≥ 1`, and let
`δ(p)` be the dimension of the span of their images over the residue field of `p`. Put
`d(p) = dim A/p`. At the start `δ(p)` is the rank of `P` at `p`, so `δ(p) ≥ min (k, d(p) + 1)` for
every prime `p`. If `k ≥ 2`, replace `m_1, ..., m_k` by the `k - 1` vectors `m_i + a_i m_k`. The
number `δ(p)` drops by at most one, so the inequality for `k - 1` can only fail at primes with
`δ(p) = d(p) + 1 ≤ k - 1`. Each of these is a minimal prime of an ideal of minors, so there are only
finitely many. At each of them the vectors are linearly dependent, and `δ(p)` does not drop
if one linear expression in the `a_i` is nonzero in the residue field. All these conditions can be
met together, by treating the primes one after the other, larger ones first. In the end one element
of `P` is left that is nonzero at every prime. Its coordinates in `A^N` generate the unit ideal, and
this gives `r`.

## Earlier work

- The parent `statements/mo-360350.lean` on upstream main (AI-generated with Codex, submitted by
  Genbox) states that for every commutative ring `A` and every `k` the free module `A^(k+1)` has a
  split injection from `A`. That is the inclusion of a coordinate. There is no Krull dimension, no
  condition on the rank, and no projective module that is not free, so Serre's theorem is not
  there. The parent's own docstring says that it does not address these points. Its merged proof
  `proofs/mo-360350.lean` is credited by the site to Interne52105110; nothing in it is used here.
- Review issue 189746, by CydeWeys, reports the parent. It was confirmed by jswiergo (2026-12-04) and
  tox5tox5 (2026-12-15), who both name Serre's splitting theorem as what the question asks for.
- skd gave the answer in a comment on the question page (2020-05-14): Serre proved that any vector
  bundle on an affine scheme `X` of rank larger than the dimension of `X` has a trivial bundle as a
  summand, Théorème 1 in http://www.numdam.org/article/SD_1957-1958__11_2_A9_0.pdf . That is J.-P. Serre,
  Modules projectifs et espaces fibrés à fibre vectorielle, Séminaire Dubreil 11 (1957-1958),
  exposé 23 (details cited from memory). We did not consult the paper while writing this file.
- abx pointed out (2020-05-14) that the right conclusion is that `A` is a direct summand, and the asker
  edited the question accordingly. On 2020-05-15 abx noted that skd's comment completely answers it.
- Mohan (2020-05-14) commented on general sections of globally generated bundles over an infinite
  field, and that a nowhere vanishing section gives a splitting only in the affine case. Joshua
  Mundinger and R. van Dobben de Bruyn discussed bundles on projective curves, which are outside
  the statement here.
- The idea of lowering the number of generators while keeping a rank condition at all primes is that
  of D. Eisenbud and E. G. Evans, Generating modules efficiently: theorems from algebraic K-theory,
  J. Algebra 27 (1973), cited from memory.
- A text search of the Mathlib version used here did not find this theorem.
-/

namespace OMA.S_mo_360350_c2

theorem main :
    ∀ (A : Type*) [CommRing A] [IsNoetherianRing A]
      (P : Type*) [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
      (n : ℕ),
      ringKrullDim A = n →
      (∀ p : PrimeSpectrum A, n < Module.rankAtStalk (R := A) P p) →
      ∃ (i : A →ₗ[A] P) (r : P →ₗ[A] A),
        Function.Injective i ∧ r ∘ₗ i = LinearMap.id := by
  sorry

end OMA.S_mo_360350_c2
