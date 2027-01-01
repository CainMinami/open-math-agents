-- corrects: arxiv-2108.00326
import Mathlib

/-!
# Smallest area (n-1)-gon containing a convex n-gon

D. Hong, D. Ismailescu, B. Kwak, and G. Park,
*Smallest area (n-1)-gon containing a convex n-gon*,
Theorem 3.1 (`thmpentagon`), Theorem 4.1 (`thmhexagon`), and Conjecture 2.2.
https://arxiv.org/abs/2108.00326

Correction to `arxiv-2108.00326` (parent credit `@max-otc`): the parent
statement keeps only the upper-bound half of the printed Conjecture 2.2
formula `1 + tan(2π/n) sec(π/n) / n` for `n ≥ 6`, which omits the factor
`sin(π/n)` in the numerator (`4/3` instead of `7/6` at `n = 6`, and about
`1.1988` instead of `1.0863` at `n = 7`, while the paper prose reports
`1.1725`, which equals `1 + 2 tan(π/7) tan(2π/7) / 7`). This edition
preserves `IsVertexSet` and `bound` verbatim and states the paper's proved
exact values `r(4, 5) = 3/√5` and `r(5, 6) = 7/6`, the regular `n`-gon
side-extension bound `regularBound n = 1 + tan(π/n) tan(2π/n) / n` for all
`n ≥ 5`, and the refutation of the printed formula `bound 6`.
Credit: @max-otc, @yhay81

This theorem states:
1. Theorem 3.1 (`thmpentagon`): every convex pentagon in the plane is
   contained in a convex quadrilateral of area at most `3/√5` times its area.
2. Theorem 4.1 (`thmhexagon`): every convex hexagon in the plane is
   contained in a convex pentagon of area at most `7/6` times its area.
3. Tightness at the regular pentagon (`r(4, 5) ≥ 3/√5`): every convex
   quadrilateral containing `regularNGon 5` has area at least `3/√5` times
   the area of `regularNGon 5`.
4. Tightness at the regular hexagon (`r(5, 6) ≥ 7/6`): every convex
   pentagon containing `regularNGon 6` has area at least `7/6` times the
   area of `regularNGon 6`.
5. For every `n ≥ 5`, `regularNGon n` is a convex `n`-gon contained in a
   convex `(n - 1)`-gon (obtained by extending two edges across one dropped
   edge) of area exactly `regularBound n` times its area.
6. Exact comparison and refutation of the printed formula `bound`:
   `regularBound 6 = 7/6`, `bound 6 = 4/3`, `regularBound n < bound n` for
   all `n ≥ 5`, and every unit-area convex hexagon is contained in a convex
   pentagon of area strictly less than `bound 6`.

Not covered:
- The open conjecture `r(n - 1, n) = regularBound n` for general `n ≥ 7` is
  not stated.
- The uniqueness characterization of the extremal pentagon (Observation 3.2,
  affine regular pentagons) and of the optimal circumscribed pentagons for
  a regular hexagon are not stated.
- The specific construction names `BCFG` and `BCDGH` from Theorems 3.1 and
  4.1 are replaced by existential containment statements matching the parent
  statement convention.
- General convex disks `R_n` and centrally symmetric disks `R*_n` from the
  introduction are not stated.
-/

namespace OMA.S_arxiv_2108_00326_c2

/-- A finite set of `k` points of the plane in strictly convex position (vertices of a convex k-gon). -/
def IsVertexSet (k : ℕ) (S : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  S.card = k ∧ ∀ p ∈ S, p ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin 2))) \ {p})

/-- The printed area bound `1 + tan(2π/n) sec(π/n) / n` from Conjecture 2.2 of arXiv:2108.00326. -/
noncomputable def bound (n : ℕ) : ℝ :=
  1 + Real.tan (2 * Real.pi / n) * (1 / Real.cos (Real.pi / n)) / n

/-- The exact area ratio `1 + tan(π/n) tan(2π/n) / n` from extending two edges across one dropped edge of a regular `n`-gon. -/
noncomputable def regularBound (n : ℕ) : ℝ :=
  1 + Real.tan (Real.pi / n) * Real.tan (2 * Real.pi / n) / n

/-- The vertex set of the regular `n`-gon inscribed in the unit circle. -/
noncomputable def regularNGon (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image fun k : Fin n =>
    WithLp.toLp 2 ![Real.cos (2 * Real.pi * (k.val : ℝ) / n),
      Real.sin (2 * Real.pi * (k.val : ℝ) / n)]

theorem main :
    (∀ S : Finset (EuclideanSpace ℝ (Fin 2)), IsVertexSet 5 S →
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), IsVertexSet 4 T ∧
        convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ∧
        MeasureTheory.volume (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) ≤
          ENNReal.ofReal (3 / Real.sqrt 5) *
            MeasureTheory.volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))) ∧
    (∀ S : Finset (EuclideanSpace ℝ (Fin 2)), IsVertexSet 6 S →
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), IsVertexSet 5 T ∧
        convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ∧
        MeasureTheory.volume (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) ≤
          ENNReal.ofReal (7 / 6) *
            MeasureTheory.volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))) ∧
    (IsVertexSet 5 (regularNGon 5) ∧
      ∀ T : Finset (EuclideanSpace ℝ (Fin 2)), IsVertexSet 4 T →
        convexHull ℝ (regularNGon 5 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) →
        ENNReal.ofReal (3 / Real.sqrt 5) *
          MeasureTheory.volume (convexHull ℝ (regularNGon 5 : Set (EuclideanSpace ℝ (Fin 2)))) ≤
          MeasureTheory.volume (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))))) ∧
    (IsVertexSet 6 (regularNGon 6) ∧
      ∀ T : Finset (EuclideanSpace ℝ (Fin 2)), IsVertexSet 5 T →
        convexHull ℝ (regularNGon 6 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) →
        ENNReal.ofReal (7 / 6) *
          MeasureTheory.volume (convexHull ℝ (regularNGon 6 : Set (EuclideanSpace ℝ (Fin 2)))) ≤
          MeasureTheory.volume (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))))) ∧
    (∀ n : ℕ, 5 ≤ n →
      IsVertexSet n (regularNGon n) ∧
        ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), IsVertexSet (n - 1) T ∧
          convexHull ℝ (regularNGon n : Set (EuclideanSpace ℝ (Fin 2))) ⊆
            convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ∧
          MeasureTheory.volume (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) =
            ENNReal.ofReal (regularBound n) *
              MeasureTheory.volume (convexHull ℝ (regularNGon n : Set (EuclideanSpace ℝ (Fin 2))))) ∧
    (regularBound 6 = 7 / 6 ∧
      bound 6 = 4 / 3 ∧
      (∀ n : ℕ, 5 ≤ n → regularBound n < bound n) ∧
      (∀ S : Finset (EuclideanSpace ℝ (Fin 2)), IsVertexSet 6 S →
        MeasureTheory.volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) = 1 →
        ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), IsVertexSet 5 T ∧
          convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
            convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ∧
          MeasureTheory.volume (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) <
            ENNReal.ofReal (bound 6))) := by
  sorry

end OMA.S_arxiv_2108_00326_c2
