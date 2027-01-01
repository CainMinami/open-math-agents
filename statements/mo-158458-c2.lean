-- corrects: mo-158458
import Mathlib

/-!
# Non-spherical 3D convex bodies of constant brightness

Source: https://mathoverflow.net/questions/158458 (Colin D Wright, 2014-02-23).
Credit: @pankajarm

Problem text shown on lefttosolve.com for mo-158458, word for word:

  Is there a non-spherical three-dimensional body all of whose orthogonal projections onto planes have the same area?

  **Definitions**
  - The orthogonal projection (shadow) of a body in direction $u$ is its image in the plane perpendicular to $u$. The condition is that the area of this image does not depend on $u$.

  **What counts as a solution**: an explicit non-spherical body with proof that all its projections have equal area, or a proof that only the ball has this property.

  **Known**
  - The analogous question for width has a positive answer: there are non-spherical solids of constant width.

The parent statement `mo-158458` (`statements/mo-158458.lean` blob `be86a36ce58f` &
`proofs/mo-158458.lean` blob `03c46f89fa45`, added and merged in batch PR #170810 `@AndrewG179`,
created 2026-12-01, merged 2026-12-02, PR head `8fafb6690c`, merge commit `7df0cf011e`, credit
held at merge under the 48h same-batch hold and unrecorded (`solution: null`), flagged as
mis-stated by community review, withholding credit release; open batch PR #333737
`@adamwoodland-personal`, 2026-12-22, PR head `239041f159`, modifying `proofs/mo-158458.lean` to
blob `6d1796d944` as a shorter-proof edit on the same flawed parent; flagged in
`content/community_review.json` and review issue #187905) omitted convexity, allowing the landed
proof to use a punctured unit ball `closedBall 0 1 \ ball (1/4, 0, 0) (1/8)` whose intact boundary
sphere forces every orthogonal projection to equal the unit disk.

This corrected edition answers MathOverflow 158458 in the intended setting of 3D convex bodies
(bodies of constant brightness). The body built in the proof is a body of revolution about the
third axis: at the boundary point with outer unit normal at polar angle `φ`, its distance from the
axis is `sin φ * sqrt (1 + cos φ ^ 3 / 10)`, and its reciprocal Gauss curvature there is
`1 + P_3 (cos φ) / 10`, with `P_3 t = (5 t^3 - 3 t) / 2` the Legendre polynomial; the height is
the integral of `(1 + P_3 t / 10) / sqrt (1 + t^3 / 10)` from `0` to `cos φ`. The theorem states
the existence of such a body, not this formula.
**Existence of a Non-Spherical, Non-Constant-Width 3D Convex Body of Constant Brightness**:
   There exists a compact, **convex** subset `K` of `R^3` with nonempty interior such that:
   - `K` is not a Euclidean ball `Metric.closedBall c r` for any center `c` and radius `r`,
   - `K` does not even have constant width (`dirWidth K u != dirWidth K v` for some unit vectors
     `u, v`, consistent with Nakajima 1926 / Howard 2006), and
   - every orthogonal projection `(project o frame) '' K` onto any plane in `R^3` has the exact
     same 2D Lebesgue area `pi` (matching the unit ball's projection area).

Earlier work:
- MathOverflow 158458 (Colin D Wright, 2014-02-23; 0 answers; comments 2014-02-24 by Yoav Kallus,
  who identified these as bodies of constant brightness, Misha, Mohammad Farajzadeh-Tehrani,
  user25199 linking MO 138525, and Colin D Wright clarifying the intended setting of closed convex
  subsets of `R^3`).
- Classical literature: Wilhelm Blaschke (1915), Einige Bemerkungen ueber Kurven und Flaechen von
  konstanter Breite, Ber. Verh. Kgl. Saechs. Ges. Wiss. Leipzig 67 (1915), 290-297 (first
  non-spherical 3D convex body of constant brightness; smooth rotational constructions follow from
  adding small odd spherical harmonic perturbations of degree >= 3 to the reciprocal Gaussian
  curvature density in Cauchy's projection formula); Soji Nakajima (1926), Eine charakteristische
  Eigenschaft der Kugel, Jahresber. Deutsch. Math.-Verein. 35 (1926), 298-300 (under C^2
  regularity), and Ralph Howard (2006), Convex bodies of constant width and constant brightness,
  Adv. Math. 204 (2006), 241-261 (`arXiv:math/0306437`, removing regularity), showing that a 3D
  convex body with both constant width and constant brightness must be a Euclidean ball; see also
  R. J. Gardner, Geometric Tomography, and R. Schneider, Convex Bodies: The Brunn-Minkowski Theory.
- Earlier Lean on the ball (not imported here): that every shadow of a closed ball of radius `r`
  has area `pi r^2` is not part of this theorem; it is the case `d = 3` of
  `ConvexBody.projArea_closedBall` in `PaperLib/Geometry/Convex/ProjectionBody.lean`
  (google-deepmind/formal-papers, Apache-2.0, read at `829bf655c573`). That every directional
  width of a closed ball of radius `r` is `2r` is also not part of this theorem: it is a special
  case of `Convex.width_closedBall` in `PaperLib/Geometry/Convex/ApproximateGrunbaum.lean` (same
  repository and commit), whose `Convex.width` is the same definition as `dirWidth` here, up to
  the order of the inner product. The proof file keeps its own proofs of these two ball facts as
  helper lemmas, which are not claimed. PaperLib's
  `Geometry/Convex/ConstantWidth/Completion.lean` cites Howard (2006), but neither PaperLib nor
  Tau Ceti nor cslib has a non-spherical body of constant brightness. That body, with its
  convexity, its shadows of area `pi` in every direction and its non-constant width, is what this
  edition adds.
- Upstream parent `mo-158458`: merged batch PR #170810 (`@AndrewG179`, created 2026-12-01, merged
  2026-12-02, PR head `8fafb6690c`, merge commit `7df0cf011e`, adding `statements/mo-158458.lean`
  blob `be86a36ce58f` and `proofs/mo-158458.lean` blob `03c46f89fa45`, credit held at merge under
  the 48h same-batch hold and unrecorded (`solution: null`), flagged as mis-stated by community
  review, withholding credit release) proved only the non-convex punctured-ball cavity
  `closedBall 0 1 \ ball (1/4, 0, 0) (1/8)` whose boundary sphere preserves all unit-disk shadows.
  Open batch PR #333737 (`@adamwoodland-personal`, 2026-12-22, PR head `239041f159`, modifying
  `proofs/mo-158458.lean` to blob `6d1796d944`) is a shorter-proof edit on the same flawed
  non-convex parent using a different non-convex set, `closedBall 0 1 \cup sphere 0 4`.
- Review issue #187905 (opened by `@CydeWeys`, 2026-12-03; confirmed by `@jswiergo`, 2026-12-03,
  and `@tox5tox5`, 2026-12-14; closed and recorded in `content/community_review.json` 2026-12-24;
  prose review discussion only, no Lean proof of a corrected statement was posted).

The existence of such bodies is Blaschke's classical result; this edition claims only the Lean 4
formalization and its proof.
-/

namespace OMA.S_mo_158458_c2

/-- Three-dimensional Euclidean space `R^3`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Two-dimensional Euclidean plane `R^2`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Orthogonal projection from `R^3` onto the first two coordinates `R^2`. -/
def project (x : Space) : Plane :=
  WithLp.toLp 2 (fun i => x i.castSucc)

/-- Directional width of a subset `K` of `R^3` along `u`: `sup_{x in K} <x, u> - inf_{x in K} <x, u>`. -/
noncomputable def dirWidth (K : Set Space) (u : Space) : ℝ :=
  sSup ((fun x : Space => inner ℝ x u) '' K) - sInf ((fun x : Space => inner ℝ x u) '' K)

/-- Existence of a compact, convex, non-spherical, non-constant-width 3D body with nonempty
interior all of whose orthogonal projections have exact 2D Lebesgue area `pi`. -/
theorem main :
    ∃ K : Set Space,
      IsCompact K ∧
      Convex ℝ K ∧
      (interior K).Nonempty ∧
      (∀ (c : Space) (r : ℝ), K ≠ Metric.closedBall c r) ∧
      (∃ u v : Space, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ dirWidth K u ≠ dirWidth K v) ∧
      (∀ frame : Space ≃ₗᵢ[ℝ] Space,
        MeasureTheory.volume ((project ∘ frame) '' K) = ENNReal.ofReal Real.pi) := by
  sorry

end OMA.S_mo_158458_c2
