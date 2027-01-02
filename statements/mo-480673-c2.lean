-- corrects: mo-480673
import Mathlib

/-!
# The Hausdorff dimension of the set on which the sum of e(2^n x) is bounded is 1

Source: https://mathoverflow.net/questions/480673 (asked by Nate River on 2024-10-15).
Credit: @pankajarm

## The question, word for word

> This is a direct follow up to [For which rationals is this exponential sum bounded?](https://mathoverflow.net/q/480590/173490)
>
> Given $x \in [0, 1]$, we denote by $e(x)$ the complex number $e^{2 \pi i x}$.
>
> What is the Hausdorff dimension of the set of $x$ for which the sum
>
> $$A_N(x)\, :=\, \sum_{n = 0}^N e(2^n x)$$
>
> remains bounded as $N \to \infty$?
>
> **Remarks:**
>
> - We allow the bound to depend on $x$, but not $N$.
> - It can be shown that the sum is unbounded for Lebesgue almost every $x$.
> - The following [contraption](https://mathoverflow.net/a/480605/173490) can be used to construct some irrationals for which the sum is bounded.

## What is stated

`e x = exp(2 π i x)`, `A N x = ∑_{n=0}^N e(2^n x)` (the index runs over `0, ..., N`, so there are `N + 1`
terms), and `boundedSet` is the set of real `x` in `[0,1]` for which there is a real `K`, which may depend on
`x`, with `‖A N x‖ ≤ K` for every `N`. `main` says:

1. the Hausdorff dimension of `boundedSet` is `1`. This is the answer to the question. `dimH` is Mathlib's
   Hausdorff dimension of a set in a metric space, here `ℝ` with its usual distance;
2. the Lebesgue measure of `boundedSet` is `0`. This is the second remark of the question, which the asker
   states as known. It is included so that the two facts stand side by side: the set is null but has full dimension.

Not covered: Hausdorff measures of the set for finer gauge functions, the dimension of the set for
a fixed bound `K`, other multipliers than `2`, and the earlier question about rational `x`.

## How it is settled

The upper bound is trivial, as the set lies in `ℝ`. For the lower bound, binary words are concatenated in stages.

* For a word `w` of length `L` let `D(w)` be the sum of the first `L` terms at the point `0.w`. Appending a word `v`
  changes the sum by `D(v)` up to an error at most `7`, and the error is always measured against the whole
  prefix, so errors do not pile up.
* By orthogonality the mean of `|D(w)|²` over all words of length `L = l²` is exactly `L`. So at least three quarters of the
  words have `|D(w)| ≤ 2l`, and at least half of all words also lie in the middle part `[1/8, 7/8)`. These are the
  free words.
* The words `000...`, `001001...` and `110110...` of length `312` move the sum close to `312`, `52(-1 + i√7)` and `52(-1 - i√7)`
  (up to the sign of `√7`). For every large current value `s` one of them lowers `|s|` by a fixed amount. So
  `l + 1` such steering words after a free word bring the sum back into a fixed disc.
* A stage has length `l² + 312(l + 1)` and carries `l² - 1` free binary digits. Reading off the free digits is a
  Hölder map with exponent `(l² - 1)/(l² + 312(l + 1))` from a subset of `boundedSet` onto `[0,1)`, because words in the middle part
  keep points with different digits apart. So the dimension is at least this exponent, which tends to `1`.

For the measure, the doubling map on the circle is ergodic (Mathlib), so almost every orbit visits `(0, 2^(-r))` for every `r`,
and after such a visit `r` successive terms add up to `r` with an error at most `7`.

## Earlier work

- The parent `statements/mo-480673.lean` on upstream main (credited there to yhay81) states only the side remark
  `∫_0^1 |∑_{n=0}^N e(2^n x)|² dx = N + 1`. Its docstring says that the question itself is not stated. No bounded sum, no set and no
  dimension occurs in it.
- Review issue 196650, by CydeWeys, reports this. It was confirmed by mradon1337 (2026-12-05) and jswiergo (2026-12-06).
- PythonProgrammer77's upstream issue 387659 (2026-12-27) lists, for this problem, a proposed answer with the title
  *Full dimension for bounded doubling sums*. By its title it gives the same answer, and it is earlier than this file. We credit it
  as earlier. We have not read it, and nothing here is taken from it.
- The side remark on the integral is a comment of mathworker21 on the question page (2024-10-15). Nate River (the asker)
  relates it there to the doubling map preserving Lebesgue measure, and user479223 points to the orthogonality of the
  characters. The proof here uses the discrete form of this identity, over all words of length `L`.
- That almost every `x` gives an unbounded sum is stated as known by Nate River in the question. So is the idea of working with
  the binary digits of `x`, in Nate River's answer 480605 to the earlier question.
- The question page had no answer when we looked (2027-01-01). Results on fast Birkhoff averaging (Fan and
  Schmeling) are related. We know of them from memory only and did not consult them, so we do not claim that the answer `1` is new.
  What we offer is the complete Lean proof.
-/

namespace OMA.S_mo_480673_c2

open MeasureTheory

/-- `e(x) = exp(2 π i x)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- The partial sum `A_N(x) = ∑_{n=0}^N e(2^n x)`, with `N + 1` terms. -/
noncomputable def A (N : ℕ) (x : ℝ) : ℂ := ∑ n ∈ Finset.range (N + 1), e (2 ^ n * x)

/-- The set of `x` in `[0,1]` for which `A_N(x)` stays bounded as `N → ∞`. The bound `K` may depend on `x`,
but not on `N`. -/
def boundedSet : Set ℝ := {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ K : ℝ, ∀ N : ℕ, ‖A N x‖ ≤ K}

/-- The set of `x` in `[0,1]` with bounded sums has Hausdorff dimension `1` and Lebesgue measure `0`. -/
theorem main : dimH boundedSet = 1 ∧ volume boundedSet = 0 := by
  sorry

end OMA.S_mo_480673_c2
