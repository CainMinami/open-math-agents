-- corrects: arxiv-1810.10402
import Mathlib

/-!
# Cohomological Hall algebras, vertex algebras and instantons: the shuffle algebra of a quiver and the relations of the positive affine Yangian

Source: https://arxiv.org/abs/1810.10402 (Miroslav Rapcak, Yan Soibelman, Yaping Yang, Gufang Zhao, 2018-10-24)
Credit: @pankajarm

## The question
From the abstract: We conjecture that our approach works for a big class of Calabi-Yau categories,
including those associated with toric Calabi-Yau 3-folds. The approach is to let the Cohomological Hall
algebra (COHA) act on the cohomology of spiked instantons, to identify this action with one of the affine Yangian
of gl(1), and to derive a vertex algebra. The paper states the conjecture as the existence of a
vertex algebra attached to a toric Calabi-Yau 3-fold and ranks. It is informal and, to our knowledge, open.

## What is stated
This is BACKGROUND: two facts about shuffle algebras, the explicit model which the paper uses for the COHA of
C^3 in order to reach the affine Yangian. No part of the conjecture is proved.
1. For every quiver with finitely many arrows and any complex arrow weights (quivers of toric Calabi-Yau
   3-folds are allowed; their potential is ignored) the shuffle product with the factor `fac` is associative, has a
   two-sided unit, and the elements supported at single coloured points p ≠ q satisfy the quadratic relation
   fac(q, p) pt(p) ⋆ pt(q) = fac(p, q) pt(q) ⋆ pt(p).
2. For the quiver with one vertex and three loops of weights h_0, h_1, h_2 with h_0 + h_1 + h_2 = 0 (the case of C^3) the
   elements e_r = λ^r of degree one satisfy the relations (Y1) and (Y6) of the paper, which are the defining
   relations of the positive part of the affine Yangian of gl(1):
   [e_{i+3}, e_j] - 3[e_{i+2}, e_{j+1}] + 3[e_{i+1}, e_{j+2}] - [e_i, e_{j+3}] + σ_2([e_{i+1}, e_j] - [e_i, e_{j+1}])
   = -σ_3 (e_i e_j + e_j e_i), and the sum of [e_{i_1}, [e_{i_2}, e_{i_3 + 1}]] over all
   permutations of the three indices is 0. Here σ_2 and σ_3 are the second and third elementary symmetric functions of the h's.

Conventions. The paper takes symmetric polynomials in λ_1, ..., λ_n with formal parameters. Here the parameters are complex
numbers and the elements are arbitrary complex functions of finite sets of distinct (coloured) complex points; a
symmetric polynomial gives such a function by evaluation, and the product is given by the same formula,
the sum over shuffles with the factor ∏(λ' - λ'' - h)/(λ' - λ''). That the product of polynomials is again a
polynomial is not proved here. For a general quiver the factor has one numerator for each arrow from the colour of
λ' to that of λ'', and the denominator only for equal colours.

Not covered: the COHA itself (critical cohomology, potentials) and its comparison with the shuffle algebra, the
injectivity of the map from the Yangian, the Drinfeld double, the action on spiked instantons, the vertex algebras,
and everything in the conjecture on toric Calabi-Yau 3-folds.

## How it is settled
Associativity: both sides are sums over splittings into three parts. (Y1): a direct check on two
points, as in the appendix of the paper. (Y6): on three points the symmetrised sum reduces to the identity
∑ (u - 2v + w) G(u, v, w) = 0 over the orderings (u, v, w) of three numbers, where G(u, v, w) is the product of the three factors.
Part 2 is in the appendix of the paper (proof of the theorem on the positive part of the Yangian); only the
Lean proof is new. Associativity of such shuffle products is standard (Kontsevich and Soibelman).

## Earlier work
The parent stated Lemma 4.2.1 of the paper, that the critical locus of tr(A[B, C]) is the set of commuting triples; this is a short
trace computation and not the conjecture, as pointed out in issue 267168 by CydeWeys.
-/


namespace OMA.S_arxiv_1810_10402_c2

/-- The factor attached to two coloured points `p = (i, λ')` and `q = (j, λ'')` for a quiver with vertex set
`V`, arrows `E`, source and target maps `s` and `t` and torus weights `w`: the product of
`λ' - λ'' - w e` over the arrows `e` from `i` to `j`, divided by `λ' - λ''` if `i = j`. -/
noncomputable def fac {V E : Type} [DecidableEq V] [Fintype E] (s t : E → V) (w : E → ℂ)
    (p q : V × ℂ) : ℂ :=
  (∏ e : E, if s e = p.1 ∧ t e = q.1 then p.2 - q.2 - w e else 1) /
    (if p.1 = q.1 then p.2 - q.2 else 1)

/-- The shuffle product. Elements are functions of finite sets of distinct coloured points; the value of
the product at `S` is the sum over all ways to split `S` into a first part `A` and the rest. -/
noncomputable def star {V E : Type} [DecidableEq V] [Fintype E] (s t : E → V) (w : E → ℂ)
    (f g : Finset (V × ℂ) → ℂ) : Finset (V × ℂ) → ℂ :=
  fun S => ∑ A ∈ S.powerset, f A * g (S \ A) * ∏ p ∈ A, ∏ q ∈ S \ A, fac s t w p q

/-- The unit of the shuffle product, supported on the empty set. -/
noncomputable def unit {V : Type} [DecidableEq V] : Finset (V × ℂ) → ℂ :=
  fun S => if S = ∅ then 1 else 0

/-- The degree one element supported at the single coloured point `p`. -/
noncomputable def pt {V : Type} [DecidableEq V] (p : V × ℂ) : Finset (V × ℂ) → ℂ :=
  fun S => if S = {p} then 1 else 0

/-- For the quiver with one vertex: the degree one element `λ ^ r`, the image of the generator `e_r`. -/
noncomputable def gen (r : ℕ) : Finset (Unit × ℂ) → ℂ :=
  fun S => if S.card = 1 then ∏ p ∈ S, p.2 ^ r else 0

/-- The shuffle product for the quiver with one vertex and three loops of weights `h 0`, `h 1`, `h 2`. -/
noncomputable def star3 (h : Fin 3 → ℂ) (f g : Finset (Unit × ℂ) → ℂ) : Finset (Unit × ℂ) → ℂ :=
  star (fun _ => ()) (fun _ => ()) h f g

/-- The commutator for `star3`. -/
noncomputable def br (h : Fin 3 → ℂ) (f g : Finset (Unit × ℂ) → ℂ) : Finset (Unit × ℂ) → ℂ :=
  star3 h f g - star3 h g f

theorem main :
    (∀ (V E : Type) [DecidableEq V] [Fintype E] (s t : E → V) (w : E → ℂ),
      (∀ f g k, star s t w (star s t w f g) k = star s t w f (star s t w g k)) ∧
      (∀ f, star s t w unit f = f ∧ star s t w f unit = f) ∧
      (∀ p q, p ≠ q → fac s t w q p • star s t w (pt p) (pt q) =
        fac s t w p q • star s t w (pt q) (pt p))) ∧
    (∀ h : Fin 3 → ℂ, h 0 + h 1 + h 2 = 0 →
      (∀ i j, br h (gen (i + 3)) (gen j) - (3 : ℂ) • br h (gen (i + 2)) (gen (j + 1))
          + (3 : ℂ) • br h (gen (i + 1)) (gen (j + 2)) - br h (gen i) (gen (j + 3))
          + (h 0 * h 1 + h 1 * h 2 + h 0 * h 2) •
            (br h (gen (i + 1)) (gen j) - br h (gen i) (gen (j + 1))) =
        -(h 0 * h 1 * h 2) • (star3 h (gen i) (gen j) + star3 h (gen j) (gen i))) ∧
      (∀ i : Fin 3 → ℕ, ∑ σ : Equiv.Perm (Fin 3),
        br h (gen (i (σ 0))) (br h (gen (i (σ 1))) (gen (i (σ 2) + 1))) = 0)) := by
  sorry

end OMA.S_arxiv_1810_10402_c2
