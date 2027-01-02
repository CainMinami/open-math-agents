-- corrects: arxiv-2509.02365
import Mathlib

/-!
A quantization of the SL₂(ℂ) Chern-Simons invariant of tangle exteriors, https://arxiv.org/abs/2509.02365
Credit: @Harry-Jing

What the source asks. C. McPhail-Snyder defines, for every N ≥ 2, invariants Z_N^ψ of links whose complement carries
a log-decorated representation into SL₂(ℂ), and expects them to realise the quantization of complex Chern-Simons
theory. That expectation is informal; the source turns it into precise open conjectures about Z_N^ψ. One of them
(Section 5, Tangle and link invariants: Z_N^ψ is unchanged when taking the opposite log-decoration) says: if on some
components the chosen eigenline [v] of the meridian is replaced by the other eigenline [w] and the log-meridian μ by
N - 1 - μ, then Z_N^ψ does not change.

What this edition states: a PARTIAL answer, the case that the source itself settles (Section 6, Example: Hopf links).
For the positively linked, zero-framed Hopf link L_H with open component K₁, every N ≥ 2 and every pair of commuting,
simultaneously diagonalizable g₁, g₂ in SL₂(ℂ), the value Z_N^ψ(L_H, K₁) is computed in closed form for both kinds of
decoration, and the conjecture holds: changing the decoration on the closed component, on the open component, or on
both, leaves the value unchanged. The result is McPhail-Snyder's (the proposition on Hopf link values in
https://arxiv.org/abs/2509.02365 and the sentence after it).

What the earlier statement got wrong: it only said that cancelling reciprocal weights in the unit group turns one form
of the Reidemeister conditions for scalar models into another; neither Z_N^ψ nor a question of the source occurred.

NOT covered: the conjecture for any other link or tangle, the negatively linked Hopf link, pairs g₁, g₂ that are not
simultaneously diagonalizable, the source's volume and vanishing conjectures, and the informal statement that Z_N^ψ is
the quantization of Chern-Simons theory.

Conventions. e(x) = exp(2πix) and ω^x = e(x/N). Eigenvectors v are row vectors, v g = m⁻¹ v with m = e(μ), and shadow
colors u are column vectors, as in the source. The quantum dilogarithm is given by its closed form (Garoufalidis and
Kashaev, quoted in the source's appendix on dilogarithms), with the principal logarithm. If the two strands carry
different eigenlines no crossing is pinched, and the invariant is the source's state sum over the three internal
segments of the cut presentation, built from the braiding kernel; the source lets one conjugate the representation
until an admissible shadow coloring exists, and IsHopfValue says that such a coloring exists and that every one of
them, with every choice of logarithms of the segment parameters, gives the same value. If both strands carry the same
eigenline both crossings are pinched, and the invariant is computed, as in the source, from the R-matrix in highest
weight bases, as the coefficient of the highest weight vector in the partial trace. In that R-matrix the quotient of
the two q-factorials of ω^(-2μ₂) is used upside down compared with the source's printed formula: in numerical tests the
braid relation holds, and the partial trace is a scalar, only in the form used here. This does not affect the value,
since the coefficient computed here only involves entries where the quotient is 1. That g₁ and g₂ commute follows from
the other hypotheses; it is stated because it says that g₁, g₂ represent the group of the Hopf link.
-/

namespace OMA.S_arxiv_2509_02365_c2

/-- `e x = exp (2πix)`. -/
noncomputable def e (x : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- `om N x = ω^x = exp (2πix/N)`, the complex powers of the root of unity `ω = exp (2πi/N)`. -/
noncomputable def om (N : ℕ) (x : ℂ) : ℂ := e (x / N)

/-- The dilogarithm `Li₂ z = - ∫₀^z log (1 - s) / s ds`, integrated along the segment `s = t z`, `0 ≤ t ≤ 1`. -/
noncomputable def Li2 (z : ℂ) : ℂ := -∫ t in (0 : ℝ)..1, Complex.log (1 - t * z) / t

/-- The lifted dilogarithm `Li₂ (e ζ) / (2πi) + ζ log (1 - e ζ)` of the source. -/
noncomputable def ldil (ζ : ℂ) : ℂ :=
  Li2 (e ζ) / (2 * Real.pi * Complex.I) + ζ * Complex.log (1 - e ζ)

/-- The quantum dilogarithm of the source (Faddeev's function at a root of unity), in closed form:
`exp ((1/N) (- ldil ζ + ∑_{k=1}^{N-1} (N - k) log (1 - ω^(ζ+k))))`. -/
noncomputable def qdil (N : ℕ) (ζ : ℂ) : ℂ :=
  Complex.exp ((1 / N) * (-ldil ζ +
    ∑ k ∈ Finset.Ico 1 N, ((N : ℂ) - k) * Complex.log (1 - om N (ζ + k))))

/-- The second normalization of the quantum dilogarithm: `qdil (ζ + N - 1) ω^((N-1)ζ)`. -/
noncomputable def qdilT (N : ℕ) (ζ : ℂ) : ℂ := qdil N (ζ + N - 1) * om N ((N - 1) * ζ)

/-- The braiding kernel `Ω⁺_N(μ₁, μ₂ | β₁, β₂, β₃, β₄)` of a positive crossing. Strand 1 enters with segment
log-parameter `β₁` and leaves with `β₃`, strand 2 enters with `β₂` and leaves with `β₄`. -/
noncomputable def braid (N : ℕ) (μ₁ μ₂ β₁ β₂ β₃ β₄ : ℂ) : ℂ :=
  (1 / N) * ((qdil N (β₄ - β₁) * qdil N (β₂ - β₃ + μ₂ - μ₁)) /
    (qdil N (β₄ - β₃ + μ₂) * qdilT N (β₂ - β₁ - μ₁))) *
    om N (μ₁ * (β₃ - β₁) + μ₂ * (β₂ - β₄) - μ₁ * μ₂)

/-- The segment parameter `- (v e₂) / (v u)` of a segment with eigenvector `v` (a row) lying below a region with
shadow color `u` (a column). -/
noncomputable def segParam (v u : Fin 2 → ℂ) : ℂ := -(v 1) / (v ⬝ᵥ u)

/-- An admissible shadow coloring, with logarithms of its segment parameters, of the cut presentation of the Hopf
link: two positive crossings of the open strand (meridian `g₁`, eigenvector `v₁`) with the closed strand (meridian
`g₂`, eigenvector `v₂`), closed up below the diagram. The top region has color `u`, and the color is multiplied by the
matrix of a strand when one passes below it. The fields `north`, `west`, `east`, `south` say that the region
parameters (first coordinates of the colors) are nonzero. The segment parameters are nonzero because they are values
of `e`: `β₀` belongs to the two ends of the open strand, `β₃` to its middle segment, `β₄` to the closed strand between
the crossings, `β₂` to the rest of the closed strand. -/
structure Coloring (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v₁ v₂ : Fin 2 → ℂ) where
  /-- the shadow color of the top region -/
  u : Fin 2 → ℂ
  north : u 0 ≠ 0
  west : (g₁.1.mulVec u) 0 ≠ 0
  east : (g₂.1.mulVec u) 0 ≠ 0
  south : ((g₁ * g₂).1.mulVec u) 0 ≠ 0
  /-- log-parameter of the two boundary segments -/
  β₀ : ℂ
  /-- log-parameter of the outer segment of the closed strand -/
  β₂ : ℂ
  /-- log-parameter of the middle segment of the open strand -/
  β₃ : ℂ
  /-- log-parameter of the middle segment of the closed strand -/
  β₄ : ℂ
  seg₀ : e β₀ = segParam v₁ u
  seg₂ : e β₂ = segParam v₂ (g₁.1.mulVec u)
  seg₃ : e β₃ = segParam v₁ (g₂.1.mulVec u)
  seg₄ : e β₄ = segParam v₂ u

/-- The source's state sum for the cut presentation of the Hopf link: the sum over all states `(n₂, n₃, n₄)` of the
product of the two braiding kernels; the cup and the cap that close the second strand shift its parameter by
`1 - N`. -/
noncomputable def stateSum (N : ℕ) (μ₁ μ₂ β₀ β₂ β₃ β₄ : ℂ) : ℂ :=
  ∑ n₂ ∈ Finset.range N, ∑ n₃ ∈ Finset.range N, ∑ n₄ ∈ Finset.range N,
    braid N μ₁ μ₂ β₀ (β₂ + n₂) (β₃ + n₃) (β₄ + n₄) *
      braid N μ₂ μ₁ (β₄ + n₄) (β₃ + n₃) (β₂ + n₂ + 1 - N) β₀

/-- `z` is the value `Z_N^ψ(L_H, K₁)` for the representation `(g₁, g₂)` with eigenlines `[v₁] ≠ [v₂]` and log-meridians
`μ₁, μ₂`: some gauge-equivalent representation has an admissible shadow coloring, and the state sum of every such
coloring is `z`. -/
def IsHopfValue (N : ℕ) (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v₁ v₂ : Fin 2 → ℂ) (μ₁ μ₂ z : ℂ) : Prop :=
  (∃ h : Matrix.SpecialLinearGroup (Fin 2) ℂ,
    Nonempty (Coloring (h⁻¹ * g₁ * h) (h⁻¹ * g₂ * h) (Matrix.vecMul v₁ h.1) (Matrix.vecMul v₂ h.1))) ∧
  ∀ (h : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (c : Coloring (h⁻¹ * g₁ * h) (h⁻¹ * g₂ * h) (Matrix.vecMul v₁ h.1) (Matrix.vecMul v₂ h.1)),
    stateSum N μ₁ μ₂ c.β₀ c.β₂ c.β₃ c.β₄ = z

/-- The q-factorial `(a; ω)_k = (1 - a)(1 - a ω) ⋯ (1 - a ω^(k-1))`. -/
noncomputable def qp (N : ℕ) (a : ℂ) (k : ℕ) : ℂ := ∏ j ∈ Finset.range k, (1 - a * om N j)

/-- The matrix coefficient `c_{n₁ n₂}^{n₃ n₄}` of the braiding at a positive pinched crossing in highest weight bases:
strand 1 goes from weight `μ₁ - n₁` to `μ₁ - n₃` and strand 2 from `μ₂ - n₂` to `μ₂ - n₄`. It vanishes unless
`n₁ + n₂ = n₃ + n₄` and `n₂ ≤ n₄`. -/
noncomputable def pinchedBraid (N : ℕ) (μ₁ μ₂ : ℂ) (n₁ n₂ n₃ n₄ : ℕ) : ℂ :=
  if n₁ + n₂ = n₃ + n₄ ∧ n₂ ≤ n₄ then
    om N (n₃ * (n₂ - 2 * μ₂) + μ₁ * μ₂) * (qp N (om N (-2 * μ₂ + n₂)) (n₄ - n₂) * qp N (om N 1) n₁) /
      (qp N (om N 1) (n₄ - n₂) * qp N (om N 1) n₃)
  else 0

/-- The value `Z_N^ψ(L_H, K₁)` when both strands carry the same eigenline, with log-meridians `μ₁, μ₂`: the
coefficient of the highest weight vector (`n₁ = n₅ = 0`) in the partial trace of the two braidings over the closed
strand, the downward evaluation map contributing `ω^(-(N-1)(μ₂ - n₂))`. -/
noncomputable def pinchedValue (N : ℕ) (μ₁ μ₂ : ℂ) : ℂ :=
  ∑ n₂ ∈ Finset.range N, ∑ n₃ ∈ Finset.range N, ∑ n₄ ∈ Finset.range N,
    pinchedBraid N μ₁ μ₂ 0 n₂ n₃ n₄ * pinchedBraid N μ₂ μ₁ n₄ n₃ n₂ 0 * om N (-(N - 1) * (μ₂ - n₂))

/-- The bracket `{x}_ω = ∑_{k=0}^{N-1} ω^((N-1-2k)x)`, that is `(ω^(Nx) - ω^(-Nx)) / (ω^x - ω^(-x))` whenever the
denominator is not zero. -/
noncomputable def bracket (N : ℕ) (x : ℂ) : ℂ := ∑ k ∈ Finset.range N, om N ((N - 1 - 2 * k) * x)

/-- Hopf link values and the opposite decoration conjecture for the Hopf link. Here `[v]` and `[w]` are the two common
eigenlines of `g₁` and `g₂`, and `e μ₁`, `e μ₂` are the eigenvalues selected by `[v]`. The clauses are: the value for
the decoration `([v], [v])`; the value for `([v], [w])` and any log-meridian `ν` of `(g₂, [w])`; and equality of the
value for `([v], [v]; μ₁, μ₂)` with the values for the opposite log-decoration on the closed component, on the open
component, and on both. -/
theorem main : ∀ N : ℕ, 2 ≤ N → ∀ (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ), g₁ * g₂ = g₂ * g₁ →
    ∀ v w : Fin 2 → ℂ, LinearIndependent ℂ ![v, w] → ∀ μ₁ μ₂ : ℂ,
    Matrix.vecMul v g₁.1 = e (-μ₁) • v → Matrix.vecMul v g₂.1 = e (-μ₂) • v →
    Matrix.vecMul w g₁.1 = e μ₁ • w → Matrix.vecMul w g₂.1 = e μ₂ • w →
    pinchedValue N μ₁ μ₂ =
        om N (2 * μ₁ * μ₂ - (N - 1) * (μ₁ + μ₂ + 1 / 2)) * bracket N (μ₁ + 1 / 2) ∧
      (∀ ν : ℂ, e ν = e (-μ₂) → IsHopfValue N g₁ g₂ v w μ₁ ν
        (om N (-2 * μ₁ * ν + (N - 1) * (μ₁ + ν + 1 / 2)) * bracket N (μ₁ + 1 / 2))) ∧
      IsHopfValue N g₁ g₂ v w μ₁ (N - 1 - μ₂) (pinchedValue N μ₁ μ₂) ∧
      IsHopfValue N g₁ g₂ w v (N - 1 - μ₁) μ₂ (pinchedValue N μ₁ μ₂) ∧
      pinchedValue N (N - 1 - μ₁) (N - 1 - μ₂) = pinchedValue N μ₁ μ₂ := by sorry

end OMA.S_arxiv_2509_02365_c2
