-- corrects: arxiv-2108.10498
import Mathlib

/-!
A formalism of abstract quantum field theory of summation of fat graphs, https://arxiv.org/abs/2108.10498
Credit: @Harry-Jing

What the source asks. Zhiyuan Wang and Jian Zhou conjecture (Conjectures 9.1 and 9.2 of the paper) that, for a suitable
Feynman rule, the realization of their quadratic recursion for the abstract n-point functions W_{g,n} is equivalent to
the Eynard-Orantin topological recursion on the spectral curve coming from W_{0,1}, with Bergman kernel coming from
W_{0,2}, so that the realized W_{g,n} are the Eynard-Orantin invariants of that curve.

What this edition states: a PARTIAL answer, the one case that the paper itself records as settled, the Hermitian
one-matrix model with 't Hooft coupling t (any nonzero complex number). The realized quadratic recursion
(Theorem 8.1 of the paper) is equivalent to the Eynard-Orantin recursion on the fat spectral curve x^2 - 4 y^2 = 4 t:
a family of n-point functions satisfies the quadratic recursion if and only if the differentials W'_{g,n} dx_1 ... dx_n
are the Eynard-Orantin invariants omega_{g,n} of that curve, for all genera g and all n at least 1; and such a family
exists. The result is Jian Zhou's: it is Theorem 9.1 of https://arxiv.org/abs/2108.10498 (omega^Herm = omega^EO), quoted
there from his earlier paper on the Hermitian one-matrix model. The case t = 1 is the enumeration of fat graphs and the
Catalan curve (Dumitrescu, Mulase, Safnuk, Sorkin; Mulase, Sulkowski).

What the earlier statement got wrong: it only said that two bookkeeping operators on sets of hollow vertices commute, and
contained neither W_{g,n}, nor the quadratic recursion, nor a spectral curve, nor the topological recursion.

NOT covered: the conjecture for other Feynman rules (open in the paper), the quantum spectral curve (Conjecture 9.3), and
the theorem of the paper that the generating functions of fat graphs do satisfy the quadratic recursion; here the n-point
functions enter through that recursion.

Conventions. The curve is parametrized by z with x = z + t/z and y = (t/z - z)/2, its involution is z -> t/z, its branch
points are z = T and z = -T where T^2 = t. An n-point function is a function of n points of the curve, each given by its
parameter z; on the sheet near z = infinity, W_{0,1} = (x - sqrt(x^2 - 4t))/2 is t/z. Differentials are given by their
coefficient with respect to dz_1 ... dz_n. The quadratic recursion is written multiplied by x_1, where the operator
x_1 D_{x_1,x_j} of the paper simplifies to the operator `opD` below, and it is imposed at points with pairwise distinct
values of x, since it divides by x_1 - x_j; the values at the other points are fixed by continuity (`Regular`), which the
n-point functions have because they are rational functions of the parameters. Points are indexed from 0; the
distinguished point is the one with index 0.
-/

namespace OMA.S_arxiv_2108_10498_c2

/-- The function `x = z + t/z` on the fat spectral curve `x^2 - 4 y^2 = 4 t`. -/
noncomputable def xc (t z : ℂ) : ℂ := z + t / z

/-- The function `y = (t/z - z)/2` on the fat spectral curve; it equals `-x/2 + W_{0,1}`. -/
noncomputable def yc (t z : ℂ) : ℂ := (t / z - z) / 2

/-- The involution `z ↦ t/z` of the curve: it preserves `x` and changes the sign of `y`. -/
noncomputable def sg (t z : ℂ) : ℂ := t / z

/-- The points of the curve with finite `x` that are not branch points. -/
def U (t : ℂ) : Set ℂ := {z | z ≠ 0 ∧ z ^ 2 ≠ t}

/-- A family of functions of `n` points of the curve, for all `g` and `n`. -/
abbrev Fam := ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ

/-- The points of the tuple `z` whose index lies in `J`, in increasing order of the index. -/
noncomputable def sub {n : ℕ} (z : Fin n → ℂ) (J : Finset (Fin n)) : Fin J.card → ℂ :=
  fun i => z (J.orderEmbOfFin rfl i)

/-- The derivative `d/dx` along the curve. -/
noncomputable def ddx (t : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := deriv f z / deriv (xc t) z

/-- The operator `x_a D_{x_a, x_b}` of the Hermitian one-matrix model, applied to a function `f` of one point:
`(f(a) - x_a f'(b) + x_b^2 (f/x)'(b)) / (x_a - x_b)^2`, that is
`(f(a) - f(b)) / (x_a - x_b)^2 - f'(b) / (x_a - x_b)`, where the prime is `d/dx`. -/
noncomputable def opD (t : ℂ) (f : ℂ → ℂ) (a b : ℂ) : ℂ :=
  (f a - f b) / (xc t a - xc t b) ^ 2 - ddx t f b / (xc t a - xc t b)

/-- The quadratic recursion for the `n`-point functions of the Hermitian one-matrix model: `W_{0,1} = t/z`, and for
`(g, n+1) ≠ (0, 1)` the recursion for `W_{g,n+1}(z0, z)`, whose last sum runs over ``g1 + g2 = g`` and over the splittings
of the remaining points into `J` and its complement, the two terms containing `W_{0,1}` being excluded. It is imposed
at all tuples of points of `U t` with pairwise distinct `x`. -/
def QuadRec (t : ℂ) (W : Fam) : Prop :=
  (∀ z ∈ U t, W 0 1 ![z] = t / z) ∧
  ∀ (g n : ℕ) (z0 : ℂ) (z : Fin n → ℂ), (g, n) ≠ (0, 0) → z0 ∈ U t → (∀ i, z i ∈ U t) →
    (∀ i, xc t z0 ≠ xc t (z i)) → (∀ i j, i ≠ j → xc t (z i) ≠ xc t (z j)) →
    (xc t z0 - 2 * W 0 1 ![z0]) * W g (n + 1) (Fin.cons z0 z) =
      (∑ j : Fin n, opD t (fun a => W g (({j}ᶜ : Finset (Fin n)).card + 1) (Fin.cons a (sub z {j}ᶜ))) z0 (z j))
      + (if g = 0 then 0 else W (g - 1) (n + 2) (Fin.cons z0 (Fin.cons z0 z)))
      + ∑ q : Fin (g + 1), ∑ J : Finset (Fin n),
          if (q.1 = 0 ∧ J = ∅) ∨ (g - q.1 = 0 ∧ Jᶜ = ∅) then 0
          else W q.1 (J.card + 1) (Fin.cons z0 (sub z J)) * W (g - q.1) (Jᶜ.card + 1) (Fin.cons z0 (sub z Jᶜ))

/-- The `n`-point functions are continuous at all tuples of points of `U t`, except for the pole of `W_{0,2}(z0, z1)` at
`z0 = t/z1`. -/
def Regular (t : ℂ) (W : Fam) : Prop :=
  (∀ g n, (g, n) ≠ (0, 2) → ContinuousOn (W g n) {z | ∀ i, z i ∈ U t}) ∧
  ContinuousOn (W 0 2) {z | (∀ i, z i ∈ U t) ∧ z 0 * z 1 ≠ t}

/-- The residue at `a` of `f(p) dp`: the integral of `f` over a small circle around `a`, divided by `2 π i`. -/
noncomputable def res (a : ℂ) (f : ℂ → ℂ) : ℂ :=
  Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun r : ℝ => (2 * Real.pi * Complex.I)⁻¹ * ∮ p in C(a, r), f p

/-- The recursion kernel `K(z0, p)` of Eynard and Orantin: the integral of the Bergman kernel `dz0 dq/(z0 - q)^2` in `q`
from the conjugate point of `p` to `p`, divided by `2 (y(p) - y(conjugate of p)) dx(p)`. -/
noncomputable def kernel (t z0 p : ℂ) : ℂ :=
  (1 / (z0 - p) - 1 / (z0 - sg t p)) / (2 * (yc t p - yc t (sg t p)) * deriv (xc t) p)

/-- The Eynard-Orantin invariants `omega_{g,n}` of the curve `(x, y)` with Bergman kernel `dz0 dz1/(z0 - z1)^2`, as
coefficients of `dz_0 ... dz_{n-1}`: `omega_{0,1} = y dx`, `omega_{0,2} = B`, and for the other `(g, n+1)` the sum over
the two branch points `T` and `-T` of the residues of the kernel times the quadratic expression in the previous
invariants, without the terms containing `omega_{0,1}`. The factor `deriv (sg t) p` comes from `d(t/p)`. -/
noncomputable def omegaEO (t T : ℂ) : (g n : ℕ) → (Fin n → ℂ) → ℂ
  | _, 0, _ => 0
  | 0, 1, z => yc t (z 0) * deriv (xc t) (z 0)
  | 0, 2, z => 1 / (z 0 - z 1) ^ 2
  | g, n + 1, z =>
    ∑ a ∈ ({T, -T} : Finset ℂ), res a fun p => kernel t (z 0) p * deriv (sg t) p *
      ((if _ : g = 0 then 0 else omegaEO t T (g - 1) (n + 2) (Fin.cons p (Fin.cons (sg t p) (Fin.tail z))))
      + ∑ q : Fin (g + 1), ∑ J : Finset (Fin n),
          if _ : (q.1 = 0 ∧ J = ∅) ∨ (g - q.1 = 0 ∧ Jᶜ = ∅) then 0
          else omegaEO t T q.1 (J.card + 1) (Fin.cons p (sub (Fin.tail z) J)) *
            omegaEO t T (g - q.1) (Jᶜ.card + 1) (Fin.cons (sg t p) (sub (Fin.tail z) Jᶜ)))
termination_by g n => 2 * g + n
decreasing_by
  · omega
  · have h1 := Finset.card_add_card_compl J
    have h2 : Jᶜ.card = 0 ↔ Jᶜ = ∅ := Finset.card_eq_zero
    simp only [Fintype.card_fin] at h1
    grind
  · have h1 := Finset.card_add_card_compl J
    have h3 : J.card = 0 ↔ J = ∅ := Finset.card_eq_zero
    simp only [Fintype.card_fin] at h1
    grind

/-- The shifted functions `W'`: `W'_{0,1} = -x/2 + W_{0,1}`, `W'_{0,2} = 1/(x_0 - x_1)^2 + W_{0,2}`, and
`W'_{g,n} = W_{g,n}` otherwise. -/
noncomputable def shifted (t : ℂ) (W : Fam) : Fam
  | 0, 1, z => -xc t (z 0) / 2 + W 0 1 z
  | 0, 2, z => 1 / (xc t (z 0) - xc t (z 1)) ^ 2 + W 0 2 z
  | g, n, z => W g n z

/-- For every nonzero `t = T^2`: there is a regular family satisfying the quadratic recursion of the Hermitian one-matrix
model, and a regular family satisfies that recursion if and only if `W'_{g,n} dx_0 ... dx_{n-1}` is the Eynard-Orantin
invariant `omega_{g,n}` of the curve `x^2 - 4 y^2 = 4 t` for all `g` and all `n ≥ 1`. -/
theorem main : ∀ t T : ℂ, t ≠ 0 → T ^ 2 = t →
    (∃ W : Fam, Regular t W ∧ QuadRec t W) ∧
    ∀ W : Fam, Regular t W →
      (QuadRec t W ↔
        ∀ (g n : ℕ) (z : Fin (n + 1) → ℂ), (∀ i, z i ∈ U t) → (∀ i j, i ≠ j → xc t (z i) ≠ xc t (z j)) →
          shifted t W g (n + 1) z * ∏ i, deriv (xc t) (z i) = omegaEO t T g (n + 1) z) := by sorry

end OMA.S_arxiv_2108_10498_c2
