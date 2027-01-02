-- corrects: arxiv-2111.01518
import Mathlib

/-!
Multiple recurrence and convergence without commutativity, https://arxiv.org/abs/2111.01518
(Nikos Frantzikinakis, Bernard Host).

Question: let `T, S` be measure preserving maps of a probability space, not assumed to commute, with `T` of
zero entropy. Is there, for every set `A` of positive measure, an `n` with `μ(A ∩ T⁻ⁿA ∩ S⁻ⁿA) > 0`, and do the
averages of `f(Tⁿx) g(Sⁿx)` converge in `L²`? The paper settles iterates `n, n^k` with `k ≥ 2`; "the case `k = 1`
remains an open problem".

Partial answer (recurrence, `k = 1`): `main` proves that arbitrarily large such `n` exist when `T` is rigid, with
`S` an arbitrary measure preserving map and no commutation assumed. Rigid means here: for each measurable
`A`, `μ(A Δ T⁻ⁿA)` is arbitrarily small for arbitrarily large `n`; rigid maps are a well-known class of zero
entropy maps that contains all systems with discrete spectrum and some weakly mixing ones (these facts are
background, not proved here). Second part: every translation of a compact group with Haar measure is rigid in this
sense, so the conclusion holds for it. Recurrence for zero entropy maps that are not rigid is not treated, nor is
the convergence of the averages. The convergence half has since been answered no: T. Austin (arXiv:2407.08630,
with examples where `T` and `S` are both rigid) and W. Huang, S. Shao, X. Ye (arXiv:2407.10728). We did not check
whether the recurrence result for rigid `T` is in the literature.

The parent stated only an algebraic lemma about polynomial coefficients, with no dynamical system.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2111_01518_c2

open MeasureTheory

/-- Every measurable set returns almost to itself under arbitrarily large iterates of `T`. -/
def Rigid {X : Type} [MeasurableSpace X] (μ : Measure X) (T : X → X) : Prop :=
  ∀ A : Set X, MeasurableSet A → ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ n ≥ M,
    μ.real (symmDiff A (T^[n] ⁻¹' A)) < ε

/-- Double recurrence along `n, n`, with arbitrarily large return times. -/
def DoubleRecurrence {X : Type} [MeasurableSpace X] (μ : Measure X) (T S : X → X) : Prop :=
  ∀ A : Set X, MeasurableSet A → 0 < μ A → ∀ M : ℕ, ∃ n ≥ M,
    0 < μ (A ∩ T^[n] ⁻¹' A ∩ S^[n] ⁻¹' A)

theorem main :
    (∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T S : X → X),
      MeasurePreserving T μ μ → MeasurePreserving S μ μ → Rigid μ T → DoubleRecurrence μ T S) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
        [μ.Regular] (g : G) (S : G → G), MeasurePreserving S μ μ →
      Rigid μ (fun x => g * x) ∧ DoubleRecurrence μ (fun x => g * x) S) := by sorry

end OMA.S_arxiv_2111_01518_c2
