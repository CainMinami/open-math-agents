-- corrects: mo-339798
import Mathlib

/-!
# Closure of the space of holomorphic functions on the open disk with respect to a Hardy-space-like semi-norm: all four questions

Source: https://mathoverflow.net/questions/339798 (asked by MCS on 2019-09-03).
Credit: @pankajarm

## The questions on Left to Solve, word for word

> With the spaces $\mathcal A(\mathbb D)$, $\mathcal H(\mathbb D)$ and $\mathcal D(\mathbb D)$ defined below:
>
> 1. Are there functions in $\mathcal A(\mathbb D)$ that are not in $\mathcal H(\mathbb D)$?
> 2. Is $\mathcal H(\mathbb D)$ dense in $\mathcal A(\mathbb D)$, for the norm topology of $\mathcal H(\mathbb D)$ or for uniform convergence on compact subsets of $\mathbb D$?
> 3. What are the answers to 1 and 2 with $\mathcal D(\mathbb D)$ in place of $\mathcal A(\mathbb D)$? In particular, what can be said about $V$ if $\varsigma_V$ is not in $\mathcal H(\mathbb D)$?
> 4. Let $V\subseteq\mathbb N_0$ have a natural density. Is there a set $W$, whose symmetric difference with $V$ has density zero, such that $\varsigma_W$ is in $\mathcal H(\mathbb D)$ or is a limit of functions in $\mathcal H(\mathbb D)$?
>
> **Definitions**
> - $\mathbb D$ is the open unit disk in $\mathbb C$, and $\mathcal A(\mathbb D)$ is the space of all holomorphic functions $f:\mathbb D\to\mathbb C$.
> - The semi-norm is
> $$\|f\|=\sqrt{\lim_{r\uparrow1}(1-r)\int_0^1\left|f(re^{2\pi it})\right|^2dt}.$$
> - $\mathcal H(\mathbb D)$ is the closure of the quotient of $\{f\in\mathcal A(\mathbb D):\|f\|<\infty\}$ by the kernel of the semi-norm. So a function belongs to $\mathcal H(\mathbb D)$ through its class modulo the kernel.
> - For $V\subseteq\mathbb N_0=\{0,1,2,\dots\}$ the set-series of $V$ is $\varsigma_V(z)=\sum_{v\in V}z^v$, and $\mathcal D(\mathbb D)=\{\varsigma_V:V\subseteq\mathbb N_0\}$ is the set of "digital functions" (coefficients $0$ or $1$).
>
> **What counts as a solution**: for each question, a proof or a counterexample. For question 3, a condition on $V$ that decides whether $\varsigma_V\in\mathcal H(\mathbb D)$. Where a limit in the definition may fail to exist, or a question depends on how classes are compared with functions, state the convention used.
>
> **Known**: if $V$ has density zero, then $\varsigma_V$ lies in the kernel of the semi-norm.

## Conventions

- `A` is the set of functions `ℂ → ℂ` that are complex differentiable on the open unit ball. Values
  outside the disk are never used: every definition below looks only at points of the disk.
- `mean f r` is `(1 - r) ∫₀¹ |f(r e^{2πit})|² dt`, the quantity under the limit.
- The limit is read literally. `FiniteNorm` is the set of `f` in `A` for which `mean f r` converges
  to a real number as `r ↑ 1`. The limit need not exist, and then `f` is not in `FiniteNorm`.
- To speak of closure and density for all of `A`, where the limit may not exist, the distance
  `gap f g` is the upper limit of `√(mean (f - g) r)`, with values in `[0, ∞]`. When the limit
  exists this is exactly the semi-norm of `f - g`.
- `H` is the set of `f` in `A` that are at distance `0` from `FiniteNorm`, the closure asked for.
  Functions are used in place of classes modulo the kernel; clause (0) says that this is harmless,
  since `H` contains with `f` every `g` in `A` with `gap f g = 0`.
- `HasDensity V d` says that `#(V ∩ {0, ..., N-1}) / N → d`, the natural density.

## What is stated

0. `H = FiniteNorm` (the closure adds no functions), and `H` is a union of classes.
1. Yes: some `f` in `A` is not in `H`, and even has distance `∞` from every member of `H`.
2. `H` is not dense in `A` for the semi-norm distance; it is dense in `A` for uniform convergence
   on compact subsets of the disk.
3. Every set-series is in `A`. For every `V`, `ς_V` is in `H` if and only if `V` has a natural
   density. If the density is `d` then `mean ς_V r → d/2`, so `‖ς_V‖² = d/2`. Some digital function
   is not in `H`. `H` is not dense in the digital functions for the semi-norm distance. The digital
   functions in `H` are dense in all digital functions uniformly on compact subsets of the disk.
   So what can be said about `V` when `ς_V` is not in `H` is exactly that `V` has no natural density.
4. Yes: if `V` has a natural density there is such a `W` with `ς_W` in `H`, and in fact every `W`
   whose symmetric difference with `V` has density zero has `ς_W` in `H`, in particular `W = V`.
5. What changes if `lim` is read as an upper limit. Let `UpperFinite` be the set of `f` in `A` with
   `gap f 0 < ∞`. It is closed for `gap`. Some `f` in `A` has distance `∞` from all of it, it is
   dense in `A` uniformly on compact sets, and it contains every digital function. So the answers to
   1, 2 and 4 are the same as under the literal reading. The answer to 3 does depend on the reading:
   with an upper limit no digital function is left out, and with the literal limit the ones left out
   are those of the sets `V` without natural density. The literal limit is the one in the source,
   and it is the one used in clauses (0) to (4).

## How it is settled

(1) and the negative half of (2) use `1/(1-z)²`, whose mean tends to `∞`, with the triangle
inequality for `√(mean · r)`. The positive half of (2) uses Taylor polynomials, whose means tend to
`0`. For (3), Parseval gives `mean ς_V r = (1-r) ∑_{v ∈ V} r^{2v}`. Density implies the limit by
summation by parts (Abel). The converse is the Hardy-Littlewood Tauberian theorem for coefficients
`0` and `1`, proved here by Karamata's method with polynomial approximation. The set without density
is the set of `n` whose binary logarithm (rounded down) is even.

## Earlier work

- The parent `statements/mo-339798.lean` (proved by pankajarm, pull request 178773, merged
  2026-12-05) states only that some `f` in `A` has `mean f r → ∞`. That is part of question (1). Questions (2), (3)
  and the closing question on natural density are missing, as its docstring says. This was
  reported in review issue 249241 and confirmed there by jagraj28 (2026-12-11), Cameron-Lyons
  (2026-12-15) and jswiergo (2026-12-17). The lower bound for the mean of `1/(1-z)²` is reused from
  the proof of the parent.
- reuns, in a comment on the question (2019-09-03), answered (1) with the example `e^{1/(z+1)}`.
- Yemon Choi, in a comment (2019-09-04), asked why the limit in the definition should be finite.
- MCS, the asker, in a comment (2019-09-04), pointed to the Hardy-Littlewood Tauberian theorem and
  said that set-series of sets with natural density have finite semi-norm.
- Cameron-Lyons, in the review comment of 2026-12-15 on issue 249241, noted that Parseval bounds the
  mean of a digital function by `1/(1+r)`, that natural density `d` gives the limit `d/2` by Abel
  summation, and that one can take `W = V` in question (4). The same comment gives two sets of
  density `1/2` whose set-series have a sum without a limit, so that the functions of finite
  semi-norm do not form a vector space. That remark is not stated or proved here; it is why `H` is
  treated as a set of functions and not as a normed space.
- The Tauberian theorem is due to Hardy and Littlewood, and the method of proof to Karamata.
-/

namespace OMA.S_mo_339798_c2

open Filter Topology

/-- The holomorphic functions on the open unit disk (values outside the disk are irrelevant). -/
def A : Set (ℂ → ℂ) := {f | DifferentiableOn ℂ f (Metric.ball 0 1)}

/-- The quantity `(1 - r) ∫₀¹ |f(r e^{2πit})|² dt` whose limit as `r ↑ 1` is the squared semi-norm. -/
noncomputable def mean (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  (1 - r) * ∫ t in (0:ℝ)..1, ‖f (r * Complex.exp (2 * Real.pi * t * Complex.I))‖ ^ 2

/-- The holomorphic functions of finite semi-norm: the limit exists and is a real number. -/
def FiniteNorm : Set (ℂ → ℂ) :=
  {f | f ∈ A ∧ ∃ L : ℝ, Tendsto (mean f) (𝓝[<] 1) (𝓝 L)}

/-- The semi-norm distance, with the upper limit so that it is defined for all pairs. -/
noncomputable def gap (f g : ℂ → ℂ) : ENNReal :=
  limsup (fun r : ℝ => ENNReal.ofReal (√(mean (f - g) r))) (𝓝[<] 1)

/-- `S` is dense in `T` for the semi-norm distance. -/
def NormDense (S T : Set (ℂ → ℂ)) : Prop :=
  ∀ f ∈ T, ∀ ε : ENNReal, 0 < ε → ∃ h ∈ S, gap f h < ε

/-- `S` is dense in `T` for uniform convergence on compact subsets of the open unit disk. -/
def CompactDense (S T : Set (ℂ → ℂ)) : Prop :=
  ∀ f ∈ T, ∀ K : Set ℂ, K ⊆ Metric.ball 0 1 → IsCompact K →
    ∀ ε : ℝ, 0 < ε → ∃ h ∈ S, ∀ z ∈ K, ‖f z - h z‖ < ε

/-- The closure of the functions of finite semi-norm. -/
def H : Set (ℂ → ℂ) :=
  {f | f ∈ A ∧ ∀ ε : ENNReal, 0 < ε → ∃ h ∈ FiniteNorm, gap f h < ε}

/-- The set-series `∑_{v ∈ V} z^v`. -/
noncomputable def setSeries (V : Set ℕ) (z : ℂ) : ℂ := ∑' v : V, z ^ (v : ℕ)

/-- The digital functions. -/
def Digital : Set (ℂ → ℂ) := Set.range setSeries

/-- `V` has natural density `d`. -/
def HasDensity (V : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun N : ℕ => ((V ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 d)

/-- The functions of finite semi-norm if `lim` is read as an upper limit (used in clause 5 only). -/
def UpperFinite : Set (ℂ → ℂ) := {f | f ∈ A ∧ gap f 0 < ⊤}

theorem main :
    -- (0) the closure adds nothing, and membership depends only on the class modulo the kernel
    (H = FiniteNorm ∧ ∀ f ∈ H, ∀ g ∈ A, gap f g = 0 → g ∈ H) ∧
    -- (1) some holomorphic function is not in `H`, and is even infinitely far from `H`
    (∃ f ∈ A, f ∉ H ∧ ∀ h ∈ H, gap f h = ⊤) ∧
    -- (2) density of `H` in `A`, no for the semi-norm, yes uniformly on compact sets
    (¬ NormDense H A ∧ CompactDense H A) ∧
    -- (3) digital functions
    (Digital ⊆ A ∧
      (∀ V : Set ℕ, setSeries V ∈ H ↔ ∃ d : ℝ, HasDensity V d) ∧
      (∀ (V : Set ℕ) (d : ℝ), HasDensity V d →
        Tendsto (mean (setSeries V)) (𝓝[<] 1) (𝓝 (d / 2))) ∧
      (∃ f ∈ Digital, f ∉ H) ∧
      ¬ NormDense H Digital ∧
      CompactDense (H ∩ Digital) Digital) ∧
    -- (4) sets with a natural density
    (∀ (V : Set ℕ) (d : ℝ), HasDensity V d →
      (∃ W : Set ℕ, HasDensity (symmDiff V W) 0 ∧ setSeries W ∈ H) ∧
      ∀ W : Set ℕ, HasDensity (symmDiff V W) 0 → setSeries W ∈ H) ∧
    -- (5) the same questions if `lim` is read as an upper limit
    ((∀ f ∈ A, (∀ ε : ENNReal, 0 < ε → ∃ h ∈ UpperFinite, gap f h < ε) → f ∈ UpperFinite) ∧
      (∃ f ∈ A, ∀ h ∈ UpperFinite, gap f h = ⊤) ∧
      CompactDense UpperFinite A ∧
      Digital ⊆ UpperFinite) := by
  sorry

end OMA.S_mo_339798_c2
