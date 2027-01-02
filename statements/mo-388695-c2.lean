-- corrects: mo-388695
import Mathlib

/-!
# Limiting behavior of a sequence of polynomials
Source: https://mathoverflow.net/questions/388695, asked by Richard Stanley.

Let `u_1, u_2, …` be any sequence of complex numbers with `|u_j| = 1` and `u_j ≠ 1`. For `n ≥ 1`
put `f_{1,n}(z) = z^n` and `f_{j+1,n}(z) = f_{j,n}(z+1) - u_j f_{j,n}(z-1)`; all zeros of every
`f_{m,n}` lie on the imaginary axis. The source asks what can be said about the limiting behavior
of `f_{m,n}(z)` as `m, n → ∞`, and in particular: will it always approach some scaled version of
`cosh z`?

The earlier statement mo-388695 allowed only `outScale · f(argScale · z) → c · cosh(d · z)` with no
shift of the argument, and was refuted by a parity argument alone (for `u ≡ -1` and odd `n` the
function is odd), which does not address the question.

How `main` matches the question.
* `f u n m` is `f_{m,n}` for `m ≥ 1`, with the recursion and the indexing of the source: `u j` is
  `u_j` for `j ≥ 1`; `u 0` is never used, and `f u n 0` is a junk value (equal to `f_{1,n}`).
* `Admissible u` says `|u_j| = 1` and `u_j ≠ 1` for every `j ≥ 1`, i.e. "any sequence" in the
  source.
* "Some scaled version of `cosh`" is read as generously as possible: for each pair `(m, n)` one may
  choose a factor `b`, a scale `a` and a shift `s` of the argument, all depending on `(m, n)`, and
  ask that `b · f_{m,n}(a w + s) → cosh w`. This covers every limit `c cosh(d w + e)` with
  `c, d ≠ 0` (hence also `sinh`, a shifted `cosh`).
* "Approach" is convergence locally uniformly on `ℂ` (uniformly on compact sets), the usual mode
  of convergence for entire functions; by Hurwitz's theorem it also controls the zeros, which is
  what the source is interested in.
* "As `m, n → ∞`" is the joint limit: `atTop` on `ℕ × ℕ`, i.e. both indices tend to infinity
  independently. The first sentence of the question ("what can we say") is open-ended; the precise
  question it leads to, "will it always approach some scaled version of `cosh`", is `main`.

So `main` is the assertion that the answer to the source's question is "yes". (It is refuted in
the accompanying proof: for a suitable admissible sequence, `f_{m,n}` does not approach any scaled
`cosh` along `n → ∞`, `m = n² + n + 1`. That counterexample needs `m - n` unbounded; the diagonal
`m = n`, which the asker used in his numerical experiments, is not decided by it.)

Prior work: no answers on the source page. In the comments Alexandre Eremenko wrote that the answer
"seems to depend strongly on the choice of the sequence `u_j` and on the relation between `m` and
`n`"; Richard Stanley replied that his experiments, always with `m = n`, seemed to give `cosh`.
Tom Copeland suggested a relation to the Appell (Hermite) polynomials and pointed to papers of
Bump–Ng and Coffey–Lettington on polynomials mimicking the zeta function; none of this settles the
question. Nothing else was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

open Filter Topology

namespace OMA.S_mo_388695_c2

/-- Stanley's polynomials as functions: `f u n m z = f_{m,n}(z)` for `m ≥ 1`, where
`f_{1,n}(z) = z^n` and `f_{j+1,n}(z) = f_{j,n}(z+1) - u_j f_{j,n}(z-1)` for `j ≥ 1`.
(The value at `m = 0` is a junk value, equal to `z^n`.) -/
noncomputable def f (u : ℕ → ℂ) (n : ℕ) : ℕ → ℂ → ℂ
  | 0, z => z ^ n
  | 1, z => z ^ n
  | j + 2, z => f u n (j + 1) (z + 1) - u (j + 1) * f u n (j + 1) (z - 1)

/-- The sequences allowed by the source: `|u_j| = 1` and `u_j ≠ 1` for all `j ≥ 1`
(`u 0` plays no role). -/
def Admissible (u : ℕ → ℂ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ‖u j‖ = 1 ∧ u j ≠ 1

/-- The "yes" answer to Stanley's question: for every admissible sequence `u`, after a rescaling
`w ↦ a w + s` of the argument and multiplication by a constant `b`, all depending on `(m, n)`,
the polynomials `f_{m,n}` converge to `cosh` locally uniformly on `ℂ` as `m, n → ∞` jointly. -/
theorem main :
    ∀ u : ℕ → ℂ, Admissible u →
      ∃ a b s : ℕ × ℕ → ℂ,
        TendstoLocallyUniformly
          (fun (mn : ℕ × ℕ) (w : ℂ) => b mn * f u mn.2 mn.1 (a mn * w + s mn))
          Complex.cosh atTop := by
  sorry

end OMA.S_mo_388695_c2
