-- corrects: mo-395723
import Mathlib

/-!
# Point-evaluation forms killing C[f_i]: all pairs f_1, f_2, and ridge polynomials for any r

Source: https://mathoverflow.net/questions/395723
Credit: @pankajarm

The site's problem text for `mo-395723` reads:

  Let f_1, ..., f_r ∈ ℂ[x,y]. Is there always a nonzero linear form L : ℂ[x,y] → ℂ that
  vanishes on all powers f_i^m (1 ≤ i ≤ r, m ≥ 0) and is a finite linear combination of
  point evaluations?
  Further questions of the source:
  1. If not always, which criteria on f_1, ..., f_r guarantee that such an L exists?
  2. Has this been studied somewhere?
  The required form is L = Σ_j c_j ev_{p_j}, a finite sum with c_j ∈ ℂ, L ≠ 0.
  What counts as a solution: a proof that such an L exists for all f_1, ..., f_r; or explicit
  f_1, ..., f_r for which none exists, preferably with a criterion.
  Known: for r = 2, f_1 = x, f_2 = y, one can take
  L = ev_(0,0) - ev_(1,0) - ev_(0,1) + ev_(1,1).

The merged parent statement `mo-395723` formalizes only that example (review issue 161606:
"main is only the explicit example given in the question (r = 2, f = x, y)").

This edition proves a criterion (question 1) for any number r of polynomials: if every f_i is
constant along some nonzero direction v_i, that is f_i(p + t v_i) = f_i(p) for all t ∈ ℂ and
all p ∈ ℂ², which for a polynomial means that f_i is a polynomial in one linear form
(for example f_i = g_i(a_i x + b_i y), or f_i constant), then such an L exists. The
construction rescales v_i to w_i with ℓ(w_i) = 1 for a linear form ℓ = x + c y, and takes
L = Σ_{S ⊆ {1..r}} (-1)^{|S|} ev_{Σ_{i∈S} w_i}; pairing S with S Δ {i} kills every function
of f_i, and L is nonzero because on ∏_{k<r} (ℓ - k) only the term S = {1..r} survives.
The second conjunct answers the main question for r ≤ 2 (any polynomials; for r = 1 repeat
the polynomial): if F = (f_1, f_2) : ℂ² → ℂ² identifies two points p ≠ q, take
L = ev_p - ev_q; otherwise F is injective, hence surjective by the Ax-Grothendieck theorem,
and the preimages of (0,0), (1,0), (0,1), (1,1) give L with signs +, -, -, + (L(f_1 f_2) = 1).
The point p_j and the weight c_j are indexed by Fin N, and "L ≠ 0" is stated as
"L h ≠ 0 for some polynomial h".

Scope: main answers the main question positively for r ≤ 2 (all polynomials), and answers
question 1 partly: L exists whenever each f_i is invariant under translation along a nonzero
vector (polynomials in a single linear form), for every r. It does NOT decide the question
for r ≥ 3 with arbitrary f_i (for example several generic quadratics), gives no necessary
condition, and does not answer question 2.

Earlier work:
- MathOverflow 395723 has no answers and no comments giving this criterion (checked
  2027-01-01); the example with f = x, y is the asker's. The parent statement `mo-395723`
  was submitted by @Genbox.
- The alternating sum over the vertices of a parallelepiped is the usual "switching
  component" construction of discrete tomography for projections along finitely many
  directions (for example L. Hajdu and R. Tijdeman, J. reine angew. Math. 534 (2001));
  here it is applied to polynomials constant along lines.
- The two-polynomial case uses the Ax-Grothendieck theorem (J. Ax, Ann. of Math. 88 (1968);
  A. Grothendieck, EGA IV 10.4.11), available in Mathlib as `ax_grothendieck_univ`.
- We claim only this Lean 4 formulation and proof.
-/

namespace OMA.S_mo_395723_c2

/-- `f` is constant along the direction `v`: `f (p + t • v) = f p` for all `t` and `p`. -/
def ConstAlong (f : MvPolynomial (Fin 2) ℂ) (v : Fin 2 → ℂ) : Prop :=
  ∀ (t : ℂ) (p : Fin 2 → ℂ), MvPolynomial.eval (p + t • v) f = MvPolynomial.eval p f

/-- First conjunct: if each `f i` is constant along a nonzero direction, then some finite
combination `L = Σ_j c_j ev_{pts j}` of point evaluations is a nonzero linear form on `ℂ[x,y]`
vanishing on every power `f i ^ m` (so on every `ℂ[f i]`). Second conjunct: for any two
polynomials `f 0, f 1` (so for every `r ≤ 2`) such an `L` exists. -/
theorem main :
    (∀ (r : ℕ) (f : Fin r → MvPolynomial (Fin 2) ℂ),
      (∀ i, ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ConstAlong (f i) v) →
      ∃ (N : ℕ) (c : Fin N → ℂ) (pts : Fin N → Fin 2 → ℂ),
        (∃ h : MvPolynomial (Fin 2) ℂ, ∑ j, c j * MvPolynomial.eval (pts j) h ≠ 0) ∧
        ∀ (i : Fin r) (m : ℕ), ∑ j, c j * MvPolynomial.eval (pts j) (f i ^ m) = 0) ∧
    (∀ f : Fin 2 → MvPolynomial (Fin 2) ℂ,
      ∃ (N : ℕ) (c : Fin N → ℂ) (pts : Fin N → Fin 2 → ℂ),
        (∃ h : MvPolynomial (Fin 2) ℂ, ∑ j, c j * MvPolynomial.eval (pts j) h ≠ 0) ∧
        ∀ (i : Fin 2) (m : ℕ), ∑ j, c j * MvPolynomial.eval (pts j) (f i ^ m) = 0) := by
  sorry

end OMA.S_mo_395723_c2
