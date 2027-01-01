-- corrects: mo-433945
import Mathlib

/-!
# Is this card shuffling process weakly mixing? Yes, almost surely, for the composed shuffles

Source: https://mathoverflow.net/questions/433945 (asked by Nate River on 2022-11-05).
Credit: @pankajarm

## The question, word for word

> Consider the following continuous analogue of a card shuffling process:
>
> Let $Y_i, Z_i$ ($i \in \mathbb Z^+$) be sequences of jointly independent uniformly distributed random variables on $[0, 1]$. Denote by $M_i =: [a_i, b_i]$ the closed interval having $Y_i$ and $Z_i$ as endpoints.
>
> For each $n \in \mathbb Z_+$, let $T_n: [0, 1] \to [0, 1]$ be the (random) map defined by
>
> $$ T_n (x) = \begin{cases} x + b_n - a_n& \text{if }\; x < a_n,\\ x - a_n & \text{if }\; a_ i \leq x \leq b_n,\\ x, &\text{if }\; x > b_n. \end{cases} $$
>
> Thus each $T_n$ takes a random segment from the middle of the deck $[0, 1]$ and places it at the top of the deck.
>
> It is immediate that $T_n$ are measure preserving with respect to the Lebesgue measure, almost surely.
>
> **Question:** Is it true that $T_n$ are almost surely weakly mixing?

R W asked in a comment what the role of `n` is. The asker answered in a comment of 2022-11-05,
word for word: "@R W So we consider the composition $T_n \circ \dots \circ T_1$, and ask if in the
limit this is mixing."

The problem text on Left to Solve makes this precise, word for word:

> **Reading of the question.** A single $T_n$ fixes every point of $(b_n,1]$, so it is not even ergodic when $b_n<1$; the question is of interest for the successive shuffles $S_n=T_n\circ\cdots\circ T_1$. The natural meaning of weak mixing for this sequence is that, for all Borel sets $A,B\subseteq[0,1]$,
> $$\lim_{N\to\infty}\frac1N\sum_{n=1}^N\bigl|\lambda(S_n^{-1}A\cap B)-\lambda(A)\lambda(B)\bigr|=0.$$
>
> **What counts as a solution:** a proof or disproof that this holds almost surely. An answer using another definition of weak mixing for random sequences must state it precisely.

## What is stated

The answer is yes. Let `Y_i, Z_i` (`i = 1, 2, …`) be random variables on any probability space
`(Ω, P)`, all of them jointly independent and each uniform on `[0, 1]`. With `T_n` and
`S_n = T_n ∘ ⋯ ∘ T_1` as above (`cut` and `composed` below), and `λ` Lebesgue measure:

1. For `P`-almost every `ω`, every `T_n` maps `[0, 1]` to itself and preserves Lebesgue measure on
   `[0, 1]`. This is the remark that the source calls immediate.
2. For `P`-almost every `ω`, for all Borel sets `A, B ⊆ [0, 1]`,
   `(1/N) ∑_{n=1}^N |λ(S_n⁻¹ B ∩ A) - λ(A) λ(B)| → 0` as `N → ∞`.

The order of the quantifiers in clause 2 is the strong one. First comes one event of probability
one, and for each `ω` in it the limit holds for all pairs `A, B` at the same time. The exceptional
null set does not depend on `A` or `B`.

## Scope decisions

- The maps are those of the asker's clarification, the compositions of independent fresh cuts. The
  iterates of one sampled cut are almost surely not weakly mixing, for the reason quoted above.
- Weak mixing of a sequence of maps is not defined in the source. We use the usual definition for
  one map `T`, by Cesàro means of absolute correlation defects, with `T^n` replaced by `S_n`. This
  is also the definition in the problem text on Left to Solve.
- Not covered: strong mixing. The asker's comment says "in the limit this is mixing", while the
  title and the question say "weakly mixing". We do not claim that `λ(S_n⁻¹ B ∩ A)` tends to
  `λ(A) λ(B)` along all `n`, neither almost surely nor on average, and we give no rate.
- The maps `T_n` are written as maps of the real line by the formula of the source, and only their
  values on `[0, 1]` matter, since `A` and `B` are subsets of `[0, 1]` and almost surely every `S_n`
  maps `[0, 1]` to itself. The index `i` in the second case of the formula in the source is a
  misprint for `n`.

## How it is settled

Two cards `x, y` are moved by the same cuts. Let `U_c F (x, y) = F (T_c x, T_c y)` on `L²([0,1]²)`,
where `c` is a cut, and let `P F` be the mean of `U_c F` over a random cut `c`.

- A function `h` that is fixed by `U_c` for almost every cut is fixed for every cut, because
  `c ↦ U_c h` is continuous. Split `[0, 1]` into `N` equal blocks. Cuts at block ends move every
  ordered pair of different blocks to every other such pair, so `h` has the same integral over all
  off-diagonal cells of the `N × N` grid. Letting `N → ∞` shows that `h` is orthogonal to every
  continuous `F` with integral zero.
- So such an `F` is a limit of functions `h - P h`. For `h - P h` the Cesàro means of the
  correlations along the composed cuts are a telescoping sum plus a sum of bounded orthogonal
  random variables, and tend to zero almost surely.
- With `F(x, y) = f(x) f(y)`, where `f` has integral zero, the correlation of two cards is the
  square of the correlation defect of one card. The Cauchy-Schwarz inequality gives the absolute
  values, and a countable dense set of functions `f` gives all pairs `A, B` for one null set.

## Earlier work

- The former edition `statements/mo-433945.lean` samples one cut and states that the iterates
  `T^[k]` of this single map are not weakly mixing. The random sequence and the compositions of
  the asker's comment do not occur in it. Its merged proof is pull request 220055 by
  PhantasticUniverse (2026-12-07). The edition is flagged in the community review (issue 201485,
  reported by CydeWeys, confirmed by Cameron-Lyons and mradon1337).
- The answer "yes" and a proof on paper were given before by Cameron-Lyons, in a comment on issue
  201485 of 2026-12-16, for the same Cesàro criterion with fresh cuts, for almost every sequence of
  cuts and all measurable `A, B` at once. That comment has the idea of moving two cards by the same
  cut, the step from almost every cut to all cuts by continuity in `L²`, the product function
  `f(x) f(y)`, and the passage to all sets. It finds the fixed functions by rotations of `[0, b)`
  and uses the Birkhoff ergodic theorem and martingale convergence. We follow its plan and replace
  these two parts by the grid argument and the orthogonality argument above.
- FMB's answer on the question page (answer 434572, 2022-11-14) treats the averaged version, the
  limit of the Cesàro means of the expectations of `λ(T_k ⋯ T_1 (A) ∩ B)`. It introduces the
  averaging operator `P` for one card and reduces the averaged version to the absence of
  non-constant `P`-invariant functions, by an integral equation, with the remark
  "this should be verified !".
- In the comments on the question page, R W asked for the role of `n`, which led to the
  clarification. Christophe Leuridan remarked that the compositions do not converge pointwise
  and that each of them is an interval exchange map. FMB remarked that the iteration of one
  interval exchange map is never strongly mixing (Katok) but almost surely weakly mixing
  (Avila-Forni).
- mradon1337 confirmed the defect of the former edition in a comment on issue 201485 of 2026-12-06.
- Only the Lean proof is claimed as new here. It was written with Claude Code.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace OMA.S_mo_433945_c2

/-- The cut with ends `a ≤ b`: the segment `[a, b]` goes to the top of the deck, the cards above it
move down by `b - a`, and the cards below it stay. -/
noncomputable def shuffle (a b x : ℝ) : ℝ :=
  if x < a then x + b - a else if x ≤ b then x - a else x

/-- The random map `T_n`: the cut with ends `a_n = min (Y_n, Z_n)` and `b_n = max (Y_n, Z_n)`. -/
noncomputable def cut {Ω : Type*} (Y Z : ℕ+ → Ω → ℝ) (n : ℕ+) (ω : Ω) : ℝ → ℝ :=
  shuffle (min (Y n ω) (Z n ω)) (max (Y n ω) (Z n ω))

/-- The composition `S_n = T_n ∘ ⋯ ∘ T_1`, with `S_0` the identity. Here `n.succPNat` is the
positive integer `n + 1`. -/
noncomputable def composed {Ω : Type*} (Y Z : ℕ+ → Ω → ℝ) : ℕ → Ω → ℝ → ℝ
  | 0, _ => id
  | n + 1, ω => cut Y Z n.succPNat ω ∘ composed Y Z n ω

theorem main :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Y Z : ℕ+ → Ω → ℝ),
      (∀ i, Measurable (Y i)) → (∀ i, Measurable (Z i)) →
      iIndepFun (Sum.elim Y Z) P →
      (∀ i, P.map (Y i) = volume.restrict (Icc 0 1)) →
      (∀ i, P.map (Z i) = volume.restrict (Icc 0 1)) →
      (∀ᵐ ω ∂P, ∀ n : ℕ+, MapsTo (cut Y Z n ω) (Icc 0 1) (Icc 0 1) ∧
        MeasurePreserving (cut Y Z n ω) (volume.restrict (Icc 0 1))
          (volume.restrict (Icc 0 1))) ∧
      ∀ᵐ ω ∂P, ∀ A B : Set ℝ, A ⊆ Icc 0 1 → B ⊆ Icc 0 1 →
        MeasurableSet A → MeasurableSet B →
        Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N,
          |volume.real (composed Y Z n ω ⁻¹' B ∩ A) - volume.real A * volume.real B|) / (N : ℝ))
          atTop (𝓝 0) := by
  sorry

end OMA.S_mo_433945_c2
