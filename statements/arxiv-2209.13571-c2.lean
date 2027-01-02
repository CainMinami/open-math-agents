-- corrects: arxiv-2209.13571
import Mathlib

/-!
Uniformly expanding coupled maps: the logarithm in the uniform-in-time propagation of chaos
bound is optimal, https://arxiv.org/abs/2209.13571
Credit: @Harry-Jing

What the source asks. Tanzi and coauthors (arXiv 2209.13571) study N coupled expanding circle maps
x_i -> f_i(x_i) + (1/N) sum_j h_ij(x_i, x_j) mod 1 under the bounds (kappa, K, E) of their Assumption
on expansion, regularity and coupling. They prove that each one-coordinate marginal of the true evolution
stays, uniformly in time, within C log(2N)/N in total variation of the self-consistent (mean-field)
evolution, and they give a star network with error of order sqrt(log N)/N at times of order log N, so that
no uniform C/N bound holds. They leave open which correction is optimal: the remaining gap between
sqrt(log N) and log N is open, our upper logarithmic factor is not known to be optimal.

What this edition states. It addresses that question itself: log N is the optimal correction. For ALL admissible
bounds kappa, K, E with K > 0, E > 0 and kappa - E > 1 there is c > 0 such that for every large N some
system of N coupled maps satisfying the Assumption with exactly these bounds, started from
Lebesgue measure on the N-torus (a product law, in the class of initial laws of the paper), has at some time a
one-coordinate error of at least c log(N)/N. Together with the upper bound C log(2N)/N of the paper
(its corollary on propagation of chaos, for kappa large and E small) this closes the gap.

Whose result. The question, the model, the upper bound and the star-network mechanism are due to the paper. The
lower bound of order log N is not in the paper, which only has sqrt(log N); the argument is given in
the proof file (a star network whose hub map has a third derivative built from a Riesz product).

What is NOT covered. The upper bound of the paper is quoted, not stated or proved here; nothing is claimed
about the dependence on the number k of observed coordinates.

What the earlier statement got wrong. It stated only the cancellation of four powers of q used in an
appendix, a base-q digit fact, and not the question on the rate.

Conventions. The circle is UnitAddCircle = R/Z with its Haar probability measure; maps are given by
real lifts evaluated at the representative in [0,1), which is harmless because the lifts are periodic up to
integers; h_ii = 0 as in the paper; coordinates are indexed by Fin N; the total variation norm is the paper's
supremum over test functions bounded by 1; the C^3 norm is the maximum of the sup norms of all
partial derivatives of order at most 3.
-/

namespace OMA.S_arxiv_2209_13571_c2

open MeasureTheory

/-- The representative in `[0,1)` of a point of the circle `ℝ/ℤ`. -/
noncomputable def rep (x : UnitAddCircle) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)

/-- A system of `N` coupled circle maps, given by lifts: `f i` is a lift of the `i`-th uncoupled circle
map, `h i j` is the (doubly periodic) influence of coordinate `j` on coordinate `i`, and `h i i = 0`. -/
structure CoupledSystem (N : ℕ) where
  /-- lifts of the uncoupled maps -/
  f : Fin N → ℝ → ℝ
  /-- periodic interaction functions -/
  h : Fin N → Fin N → ℝ → ℝ → ℝ
  f_lift : ∀ i, ∃ d : ℤ, ∀ x, f i (x + 1) = f i x + d
  h_periodic_left : ∀ i j x y, h i j (x + 1) y = h i j x y
  h_periodic_right : ∀ i j x y, h i j x (y + 1) = h i j x y
  h_diag : ∀ i x y, h i i x y = 0

namespace CoupledSystem

variable {N : ℕ}

/-- The Assumption of the paper with parameters `(κ, K, E)`: everything is `C^3`, the `C^3` norms of the
interactions are at most `E`, second and third derivatives of the uncoupled maps are at most `K`, and the
infimum of `|f_i'|` exceeds `κ`. -/
def Assumption (S : CoupledSystem N) (κ K E : ℝ) : Prop :=
  (∀ i, ContDiff ℝ 3 (S.f i)) ∧
  (∀ i j, ContDiff ℝ 3 (Function.uncurry (S.h i j))) ∧
  (∀ i j, ∀ a b : ℕ, a + b ≤ 3 → ∀ x y : ℝ,
    |iteratedDeriv a (fun x' => iteratedDeriv b (S.h i j x') y) x| ≤ E) ∧
  (∀ i, ∀ x : ℝ, |iteratedDeriv 2 (S.f i) x| ≤ K ∧ |iteratedDeriv 3 (S.f i) x| ≤ K) ∧
  (∀ i, κ < ⨅ x : ℝ, |deriv (S.f i) x|)

/-- The coupled map `F` on the `N`-torus:
`F_i(x) = f_i(x_i) + (1/N) ∑_j h_ij(x_i, x_j) mod 1`. -/
noncomputable def map (S : CoupledSystem N) (x : Fin N → UnitAddCircle) : Fin N → UnitAddCircle :=
  fun i => ((S.f i (rep (x i)) + (1 / (N : ℝ)) * ∑ j, S.h i j (rep (x i)) (rep (x j)) : ℝ) :
    UnitAddCircle)

/-- The mean-field approximation `F_μ` of `F`: the influence of coordinate `j` is averaged over the
`j`-th marginal of `μ`. -/
noncomputable def meanFieldMap (S : CoupledSystem N) (μ : Measure (Fin N → UnitAddCircle))
    (x : Fin N → UnitAddCircle) : Fin N → UnitAddCircle :=
  fun i => ((S.f i (rep (x i)) + (1 / (N : ℝ)) *
    ∑ j, ∫ y, S.h i j (rep (x i)) (rep y) ∂(μ.map (fun z => z j)) : ℝ) : UnitAddCircle)

/-- The (nonlinear) self-consistent transfer operator `μ ↦ (F_μ)_* μ`. -/
noncomputable def selfConsistent (S : CoupledSystem N) (μ : Measure (Fin N → UnitAddCircle)) :
    Measure (Fin N → UnitAddCircle) :=
  μ.map (S.meanFieldMap μ)

end CoupledSystem

/-- The total variation norm of `μ - ν`, as in the paper: the supremum of `|∫ φ dμ - ∫ φ dν|` over
measurable `φ` with `|φ| ≤ 1`. -/
noncomputable def tvNorm (μ ν : Measure UnitAddCircle) : ℝ :=
  ⨆ φ : {φ : UnitAddCircle → ℝ // Measurable φ ∧ ∀ x, |φ x| ≤ 1}, |∫ x, φ.1 x ∂μ - ∫ x, φ.1 x ∂ν|

theorem main : ∀ κ K E : ℝ, 0 < K → 0 < E → 1 < κ - E →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ S : CoupledSystem N, S.Assumption κ K E ∧ ∃ (i : Fin N) (t : ℕ),
        c * Real.log N / N ≤
          tvNorm (((volume : Measure (Fin N → UnitAddCircle)).map (S.map^[t])).map (fun x => x i))
            ((S.selfConsistent^[t] volume).map (fun x => x i)) := by sorry

end OMA.S_arxiv_2209_13571_c2
