-- corrects: arxiv-1801.04636
import Mathlib

/-!
# Interior of the Lagrange spectrum just after it reaches dimension one

Source: https://arxiv.org/abs/1801.04636 (version 2), Section 1.1, Question 1: "Is it true that for
every δ > 0" the set L ∩ (-∞, a + δ) has non-empty interior? Here L is the classical Lagrange
spectrum, and a is the infimum of the t for which L ∩ (-∞, t) has Hausdorff dimension 1. The last
section states the positive answer as Conjecture 6.4: int(L ∩ (-∞, a + δ)) ≠ ∅ for all δ > 0.

**What was wrong.** The statement was Remark 5.2 of the source, a simple inclusion between dynamical
spectra. It is proved in a few lines.

**What changed.** The positive answer to Question 1 is stated, for the classical Lagrange spectrum.
This is the main claim of Conjecture 6.4. The claim there for the Markov spectrum follows from it,
since that spectrum contains L.

Notes.
* The value of an irrational number α is the limsup of 1 / (q · ‖q α‖) over the positive integers q,
  where ‖x‖ is the distance to the nearest integer. L is the set of the finite values. This is the
  usual definition by rational approximations p / q.
* The limsup is taken in the extended reals. So a badly defined limsup cannot add values to L.
* The source proves the corresponding claim for generic dynamical spectra.
* By the source, 3.33437 < a < √12. All numbers from 4.5278... on belong to L, so the claim is known
  for large δ. A positive answer implies that C(2) + C(2) contains an interval, where C(2) is the
  set of continued fractions with partial quotients 1 and 2. The source calls this an important open
  question.
-/

namespace OMA.S_arxiv_1801_04636_c2

open Filter MeasureTheory

/-- The classical Lagrange spectrum: the finite values of limsup 1 / (q ‖q α‖). -/
def lagrange : Set ℝ :=
  {x : ℝ | ∃ α : ℝ, Irrational α ∧
    limsup (fun q : ℕ => (((q : ℝ) * |(q : ℝ) * α - round ((q : ℝ) * α)|)⁻¹ : ℝ).toEReal) atTop =
      x.toEReal}

/-- The least threshold after which the spectrum has Hausdorff dimension 1. -/
noncomputable def threshold : ℝ := sInf {t : ℝ | dimH (lagrange ∩ Set.Iio t) = 1}

/-- The part of the spectrum just above the threshold has interior points. -/
theorem main : ∀ δ : ℝ, 0 < δ →
    (interior (lagrange ∩ Set.Iio (threshold + δ))).Nonempty := by
  sorry

end OMA.S_arxiv_1801_04636_c2
