-- corrects: mo-179339
import Mathlib

/-!
# Inverse Function Theorem on Zygmund Spaces, is the inverse in the same Zygmund Space?

Source: https://mathoverflow.net/questions/179339 (asked by juan rojo on 2014-08-25, last edited
2014-10-16; no answer is posted there).
Credit: @pankajarm

## The definition and the question, word for word

> Let $\Omega \subset \mathbb{R}^n$ be open. We define the Zygmund spaces $C^r_{*}(\Omega)$ with $r>0$, $r \in \mathbb{R}$ in the following way: (all the functions are allowed to have values in $\mathbb{R}^m$, via working with the components)
>
> Let $r=l+\alpha$ with $l \in \mathbb{N}$ and $0\le \alpha <1$.
>
> Case 1) If $\alpha >0$, $C^r_{*}(\Omega)$ is just the Hölder space $C^{l,\alpha}(\Omega)$.
>
> Case 2) If $\alpha =0$, $C^l_{*}(\Omega)$ is the space of functions $u$ whose partial derivatives up to order $l-1$ are continuous and bounded, and if $\beta \in \mathbb{N}^n$ denotes a multiindex of order $l-1$, then the second order difference quotients are bounded, i.e,
>
> $$\sum_{|\beta|=l-1} \displaystyle \sup_{h \ne 0, x,h} \frac{|\partial^{\beta}u(x+h)| - 2\partial^{\beta}u(x) + \partial^{\beta}u(x-h)}{|h|} < \infty$$
>
> where $x \in \Omega$ and $h$ is taken so that $x+h, x-h \in \Omega$.

> Let $s>2$, and let $\Phi=(\phi_1,\dots,\phi_n):\mathbb{R}^n \to \mathbb{R}^n$ be a $C^{s}_{*}$ mapping whose differential at $0 \in \mathbb{R}^n$ is an isomorphism, so the Inverse Function Theorem applies. My question: is the local inverse of $\Phi$ also $C^{s}_{*}$?
>
> The answer must be affirmative but I don't know how to prove it.

## What is stated

The answer is yes, for every dimension `n` and every real `s > 2`, integer or not.

`IsHolderZygmund r Ω u` is the asker's space `C^r_*(Ω)`. It says that for some natural number `l`
the map `u` is `C^l` on `Ω`, its derivatives of orders `0, ..., l` are bounded on `Ω`, and

- either `r = l + α` with `0 < α < 1` and the derivative of order `l` is Hölder continuous of
  exponent `α` on `Ω` (Case 1);
- or `r = l + 1` and the derivative `D^l u` of order `l = r - 1` satisfies
  `‖D^l u(x+h) - 2 D^l u(x) + D^l u(x-h)‖ ≤ C ‖h‖` whenever `x`, `x+h`, `x-h` lie in `Ω` (Case 2,
  the integer case, with second differences; it is not replaced by a Lipschitz condition).

The number `l` is determined by `r`, so for each `r > 0` exactly one of the cases applies.

How this relates to the asker's definition:

- The asker uses all partial derivatives of order `k` of all components; here the total derivative
  `iteratedFDeriv ℝ k u` of order `k` is used. In finite dimension the partial derivatives are the
  entries of this multilinear map, so continuity, boundedness, the Hölder condition and the second
  difference condition hold for one if and only if they hold for the other, with other constants.
  This standard translation is explained here and not proved in Lean.
- In the displayed formula of Case 2 the first bar closes too early. The numerator is read as
  `|∂^β u(x+h) - 2 ∂^β u(x) + ∂^β u(x-h)|`, as the words "second order difference quotients are
  bounded" and the problem text on Left to Solve say.
- `C^{l,α}(Ω)` is the usual space, with all derivatives up to order `l` bounded on `Ω` and a
  Hölder bound uniform on `Ω`.
- Functions are total functions in Lean, but only their values on the open set `Ω` matter.

The theorem `main` takes any open `Ω` containing `0` and any `Φ` of class `C^s_*` on `Ω`. The
asker's case is `Ω = ℝ^n`; smaller `Ω` also covers maps such as the identity, which are not
bounded on all of `ℝ^n`. It assumes that the derivative of `Φ` at `0` is an invertible linear
map, and it gives two conclusions.

1. There are open sets `U ⊆ Ω` containing `0` and `V` containing `Φ 0`, and a map `g`, such that
   `Φ` maps `U` to `V`, `g` maps `V` to `U`, they are inverse to each other there, and `g` is of
   class `C^s_*` on `V`, with bounds uniform on `V`.
2. The same holds for whichever local inverse one starts with. If `g` is continuous at `Φ 0`,
   `g (Φ 0) = 0` and `Φ (g y) = y` for all `y` near `Φ 0`, then `g` is of class `C^s_*` on some
   open set containing `Φ 0`.

Not covered: the Littlewood-Paley (Besov) description of `C^r_*(ℝ^n)`, which the asker mentions
as a remark; quantitative bounds for the constants; the values `s ≤ 2`; and the asker's auxiliary
statements (1), (2), (3) about composition, products and reciprocals as separate theorems about
global spaces on `Ω` (the proof uses local versions of them).

## How it is settled

The route is the asker's: `D(Φ⁻¹) = [DΦ ∘ Φ⁻¹]⁻¹`, so it is enough that composition with `Φ⁻¹`
and inversion of matrices keep the class one order lower. The proof works with a local class at
a point (`C^m` there, and the top order condition near the point).

- A bounded function with the second difference condition is locally Hölder of exponent `1/2`,
  by doubling the step.
- Hence the class of order zero is kept by outer composition with a `C^2` map (second order
  Taylor expansion; the squares of first differences are `O(‖h‖)`), which contains products and
  inversion of operators.
- It is kept by inner composition with a `C^2` map `g`: centre `g(x+h)` and `g(x-h)` at their
  midpoint, use the second difference condition there, and move the midpoint to `g(x)`, a
  distance `O(‖h‖^2)`, at cost `O(‖h‖)` by the exponent `1/2`.
- Induction on the order, by the chain rule, gives both facts for the class of order `m`, the
  inner map being `C^(m+1)` and `C^2`.
- The usual inverse function theorem gives a `C^N` inverse, `N ≥ 2` being the number `l` above
  for `r = s`. So `DΦ ∘ Φ⁻¹`, and then its inverse, are in the class of order `N - 1`.

## Earlier work

- juan rojo states the expected answer, the route above, and the three facts it needs. The asker
  reports a proof of the fact on reciprocals, a reference for products (Triebel's book on
  function spaces), and that composition is the open point for integer `s`, with the paper
  "Functional calculus in Hölder-Zygmund spaces" by G. Bourdaud and M. Lanza de Cristoforis, which
  the asker says treats the scalar case. We did not consult the book or the paper. The asker's
  copy of the question, https://math.stackexchange.com/questions/916912, has no answer either.
  The comments on both pages are about the double posting.
- The parent `statements/mo-179339.lean` is about functions on subsets of the line at the level
  `s = 1`, not `s > 2` in dimension `n`, and asks for a global second difference bound for the
  inverse on the whole image, with no passage to a smaller neighbourhood. That claim is false, and
  its failure says nothing about the question. This was reported in review issue 201616 by
  CydeWeys, with the counterexample `x ^ 2` on `(0, 1)` and its inverse, and confirmed by
  mradon1337 (2026-12-06) and Cameron-Lyons (2026-12-16). Cameron-Lyons notes there that the
  upstream proof file uses `arctan` on the line, whose inverse is unbounded on the whole image,
  and that this obstruction disappears on shrinking the neighbourhood.
- In the comment of 2026-12-16 on issue 201616 Cameron-Lyons sketches a local argument for
  integer `s ≥ 3`, that is, a positive answer in the hard case: the top derivative is locally
  `O(r log(e/r))` continuous, composition with the inverse is handled by centring at the midpoint
  and moving it by `O(|h|^2)`, and the top derivative of the inverse is then expressed through
  products with Lipschitz factors. The midpoint step used here is the one in that comment. The
  proof here uses the exponent `1/2` in place of the logarithm and an induction on the order.
- We claim as new only the Lean proof, not the answer or the main idea for integer `s`.
  It was written with Claude Code.
-/

namespace OMA.S_mo_179339_c2

/-- The Hölder-Zygmund space `C^r_*(Ω)` for an open set `Ω`. For some `l`, the map `u` is `C^l` on
`Ω` with bounded derivatives of orders `0, ..., l`, and either `r = l + α` with `0 < α < 1` and the
derivative of order `l` is `α`-Hölder on `Ω`, or `r = l + 1` and the second differences of the
derivative of order `l` are at most a constant times `‖h‖`. -/
def IsHolderZygmund {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ) (Ω : Set E) (u : E → F) : Prop :=
  ∃ l : ℕ, ContDiffOn ℝ l u Ω ∧
    (∀ k ≤ l, ∃ M : ℝ, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k u x‖ ≤ M) ∧
    ((∃ α : ℝ, 0 < α ∧ α < 1 ∧ r = l + α ∧
        ∃ C : ℝ, ∀ x ∈ Ω, ∀ y ∈ Ω,
          ‖iteratedFDeriv ℝ l u x - iteratedFDeriv ℝ l u y‖ ≤ C * ‖x - y‖ ^ α) ∨
      (r = l + 1 ∧
        ∃ C : ℝ, ∀ x h : E, x ∈ Ω → x + h ∈ Ω → x - h ∈ Ω →
          ‖iteratedFDeriv ℝ l u (x + h) - (2 : ℝ) • iteratedFDeriv ℝ l u x
            + iteratedFDeriv ℝ l u (x - h)‖ ≤ C * ‖h‖))

theorem main :
    ∀ (n : ℕ) (s : ℝ), 2 < s →
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsOpen Ω → 0 ∈ Ω → IsHolderZygmund s Ω Φ → (fderiv ℝ Φ 0).IsInvertible →
        (∃ (U V : Set (EuclideanSpace ℝ (Fin n)))
            (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
          IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ U ⊆ Ω ∧ Φ 0 ∈ V ∧
          Set.MapsTo Φ U V ∧ Set.MapsTo g V U ∧
          (∀ x ∈ U, g (Φ x) = x) ∧ (∀ y ∈ V, Φ (g y) = y) ∧
          IsHolderZygmund s V g) ∧
        (∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContinuousAt g (Φ 0) → g (Φ 0) = 0 → (∀ᶠ y in nhds (Φ 0), Φ (g y) = y) →
          ∃ V : Set (EuclideanSpace ℝ (Fin n)),
            IsOpen V ∧ Φ 0 ∈ V ∧ IsHolderZygmund s V g) := by
  sorry

end OMA.S_mo_179339_c2
