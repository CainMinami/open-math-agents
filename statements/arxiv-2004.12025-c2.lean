-- corrects: arxiv-2004.12025
import Mathlib

/-!
Instability of the bound state of the fibered random Schrödinger operators
(M. Duerinckx, C. Shirley, A new spectral analysis of stationary random Schrödinger operators),
https://arxiv.org/abs/2004.12025
Credit: @Harry-Jing

What the source asks. The Schrödinger operator with a stationary random potential V is fibered into
the operators H_{k,lam} = -Δ^st - 2 i k·∇^st + lam V on L²(Ω). At lam = 0 the constant function 1 is an
eigenfunction with eigenvalue 0. The paper conjectures that, when the disorder lam > 0 is turned on,
this eigenvalue dissolves in the continuous spectrum and turns into a complex resonance (its
Conjectures LRC and GRC, left open there).

What this edition states. A partial answer, not the resonance conjecture itself: the part that the
paper settles for these same operators and calls the simplest rigorous version of this key
conjecture, namely its Proposition `Instability of the bound state` (Section 2.2, proved in the
subsection of the same name). For k ≠ 0, if the Fourier transform of the covariance of V does not
vanish on the sphere of radius |k| centred at -k, in the sense of the paper
(the limit of ε⁻¹ times its mass on the shell of half-width ε exists and is positive), then there is no
C² branch lam ↦ (E lam, ψ lam), 0 ≤ lam < δ, of real eigenvalues and eigenfunctions of H_{k,lam} that
starts from (0, 1). The result is due to Duerinckx and Shirley.

What the earlier statement got wrong. It stated an elementary inequality for a regularized
maximum of a finite list (Lemma 5.10 of the paper), which says nothing about the operators H_{k,lam}.

What is NOT covered. The existence of a meromorphic extension of the resolvent and of resonances
(LRC, GRC), absolute continuity of the spectrum near 0 for lam > 0, and the decay of time correlations.

Conventions. As in Section 3 of the paper, the probability space carries a jointly measurable
measure-preserving action of ℝ^d; a random variable V₀ is identified with the stationary field
V(x, ω) = V₀((-x) +ᵥ ω), and the stationary gradient is the generator of the isometries
(T_x φ)(ω) = φ((-x) +ᵥ ω) of L²(Ω). The potential is real, centred and square integrable, with no other
assumption. Since V may be unbounded, H_{k,lam} ψ = E ψ is understood in the weakest sense used in the
paper (Appendix A), tested against all φ in H²(Ω) ∩ L^∞(Ω); every eigenfunction in the
strong sense satisfies it, so that the non-existence statement is the strongest one. The Fourier
transform of the covariance C is the finite measure `Chat` with C(x) = (2π)^(-d) ∫ exp(i x·y) dChat(y),
the normalization of the paper. Inner products are conjugate linear in the first variable.
-/

namespace OMA.S_arxiv_2004_12025_c2

open MeasureTheory Filter Topology InnerProductSpace

/-- The physical space `ℝ^d` with its Euclidean norm. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

section

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [AddAction (Space d) Ω]
  [MeasurableVAdd₂ (Space d) Ω]

/-- The isometry `T_x` of `L²(Ω)`, `(T_x φ)(ω) = φ((-x) +ᵥ ω)`: the value at `x` of the stationary
extension of the random variable `φ`. -/
noncomputable def shift (P : Measure Ω) [VAddInvariantMeasure (Space d) Ω P] (x : Space d) :
    Lp ℂ 2 P →ₗᵢ[ℂ] Lp ℂ 2 P :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun ω : Ω => (-x) +ᵥ ω) (measurePreserving_vadd (-x) P)

/-- `φ` belongs to the Sobolev space `H²(Ω)`, the domain of the stationary Laplacian: its
stationary extension `x ↦ T_x φ` is twice continuously differentiable with values in `L²(Ω)`. -/
def IsH2 (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] [AddAction (Space d) Ω]
    [MeasurableVAdd₂ (Space d) Ω] (P : Measure Ω) [VAddInvariantMeasure (Space d) Ω P]
    (φ : Lp ℂ 2 P) : Prop :=
  ContDiff ℝ 2 fun x : Space d => shift P x φ

/-- The unperturbed fibered operator `H_{k,0} φ = -Δ^st φ - 2 i k·∇^st φ`, where the stationary
Laplacian and the stationary gradient are the Laplacian and the derivative at `x = 0` of the
stationary extension `x ↦ T_x φ`. -/
noncomputable def freeOp (P : Measure Ω) [VAddInvariantMeasure (Space d) Ω P] (k : Space d)
    (φ : Lp ℂ 2 P) : Lp ℂ 2 P :=
  -(Laplacian.laplacian (fun x : Space d => shift P x φ) 0)
    - (2 * Complex.I) • fderiv ℝ (fun x : Space d => shift P x φ) 0 k

/-- `H_{k,lam} ψ = E ψ` with `H_{k,lam} = H_{k,0} + lam V`, for `ψ` in `L²(Ω)`, in the weak sense:
`⟨H_{k,0} φ + lam V φ, ψ⟩ = E ⟨φ, ψ⟩` for every `φ` in `H²(Ω) ∩ L^∞(Ω)`. -/
def IsEigenpair (P : Measure Ω) [VAddInvariantMeasure (Space d) Ω P] (V : Ω → ℝ) (k : Space d)
    (lam E : ℝ) (ψ : Lp ℂ 2 P) : Prop :=
  ∀ φ : Lp ℂ 2 P, IsH2 d P φ → MemLp φ ⊤ P →
    inner ℂ (freeOp P k φ) ψ
        + (lam : ℂ) * ∫ ω, (starRingEnd ℂ) (φ ω) * (V ω : ℂ) * ψ ω ∂P
      = (E : ℂ) * inner ℂ φ ψ

/-- The measure `Chat` is the Fourier transform of the covariance function
`C(x) = 𝔼[V(x, ·) V(0, ·)]` of the stationary field `V(x, ω) = V((-x) +ᵥ ω)`, that is,
`C(x) = (2π)^(-d) ∫ exp(i x·y) dChat(y)` for all `x`. -/
def IsCovarianceFourier (P : Measure Ω) (V : Ω → ℝ) (Chat : Measure (Space d)) : Prop :=
  ∀ x : Space d, ((∫ ω, V ((-x) +ᵥ ω) * V ω ∂P : ℝ) : ℂ)
    = ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * ∫ y, Complex.exp (((inner ℝ x y : ℝ) : ℂ) * Complex.I) ∂Chat

end

/-- Instability of the bound state (Duerinckx and Shirley): under Fermi's condition on the sphere of
radius `|k|` centred at `-k`, no `C²` branch of eigenpairs of `H_{k,lam}` starts from `(0, 1)`. -/
theorem main : ∀ (d : ℕ) (Ω : Type) [MeasurableSpace Ω] [AddAction (Space d) Ω]
    [MeasurableVAdd₂ (Space d) Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [VAddInvariantMeasure (Space d) Ω P]
    (V : Ω → ℝ) (Chat : Measure (Space d)) [IsFiniteMeasure Chat] (k : Space d),
    MemLp V 2 P → ∫ ω, V ω ∂P = 0 → IsCovarianceFourier P V Chat → k ≠ 0 →
    (∃ c : ℝ, 0 < c ∧
      Tendsto (fun ε : ℝ => ε⁻¹ *
          Chat.real (Metric.ball (-k) (‖k‖ + ε) \ Metric.ball (-k) (‖k‖ - ε)))
        (𝓝[>] 0) (𝓝 c)) →
    ¬ ∃ (δ : ℝ) (E : ℝ → ℝ) (ψ : ℝ → Lp ℂ 2 P), 0 < δ ∧
        ContDiffOn ℝ 2 E (Set.Ico 0 δ) ∧ ContDiffOn ℝ 2 ψ (Set.Ico 0 δ) ∧
        E 0 = 0 ∧ ψ 0 = Lp.const 2 P (1 : ℂ) ∧
        ∀ lam ∈ Set.Ico 0 δ, IsEigenpair P V k lam (E lam) (ψ lam) := by sorry

end OMA.S_arxiv_2004_12025_c2
