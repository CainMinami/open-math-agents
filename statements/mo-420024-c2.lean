-- corrects: mo-420024
import Mathlib

/-!
# Optimal Liouville theorem for `Δφ + γ ∑ xᵢxⱼ/|x|² φ_{xᵢxⱼ} = 0` in exterior domains

Liouville theorem for linear equation, https://mathoverflow.net/questions/420024
Credit: @Harry-Jing

What the source asks: for an exterior domain `Ω ⊂ ℝᴺ` whose closure does not contain the origin, a
Liouville theorem (`φ = 0` is the only solution) for solutions of
`Δφ + γ ∑_{i,j} (xᵢ xⱼ / |x|²) φ_{xᵢxⱼ} = 0` in `Ω` with `φ = 0` on `∂Ω` and
`sup_Ω |x|^{σ+1} |∇φ| ≤ C`. The asker has exact, optimal conditions on `γ` and `σ` when `Ω` is the
complement of the unit ball, and asks how to reach a general exterior domain, where the integration
by parts that works for `γ = 0` seems to give nothing optimal for `γ > 0`.

What this edition states (the question itself, in the whole elliptic range `γ > -1`): the condition
`σ > (N - 1)/(γ + 1) - 1` gives the Liouville theorem in EVERY exterior domain, and it is optimal:
for every `σ ≤ (N - 1)/(γ + 1) - 1` the complement of the closed unit ball carries a nonzero
solution, smooth on `ℝᴺ ∖ {0}`, with the same boundary condition and the same gradient bound.

Whose result: the thread has no answer, only a comment by Giorgio Metafune (the operator is symmetric
for the measure `|x|^r dx`, `r = (N - 1)/(γ + 1) - N + 1`), after which the asker thinks that the
Laplacian argument can be copied. The theorem for general domains as stated here is not in the
thread: it was worked out for this edition with the standard comparison method (maximum principle with
the barriers `|x|^m`), and no novelty is claimed. The radial solutions behind the optimality are those
of the asker's spherical harmonics computation; the thread does not write the condition out.

What the earlier statement got wrong: it stated only the pointwise divergence form of the operator
(the product rule behind that comment), with no domain, no boundary condition, no decay and no
Liouville theorem.

Not covered: `γ ≤ -1`, where the operator is not elliptic; whether the condition on `σ` is also
necessary in an exterior domain other than the complement of the ball; the side question whether a
continuity argument from the radial case could be used (none is needed).

Conventions: `ℝᴺ` is `EuclideanSpace ℝ (Fin N)`, `N ≥ 1`, with its Euclidean norm. An exterior domain
is an open set with bounded complement; the origin is not in its closure, as in the source. Its
boundary is not assumed smooth and it is not assumed connected, because neither is needed (so the
theorem covers the domains of the source and more). Solutions are `C²` in `Ω` and continuous on the
closure, which is weaker than smooth. `|x|^{σ+1}` is the real power, and `|x| > 0` in `Ω`.
-/

namespace OMA.S_mo_420024_c2

/-- The partial derivative `∂g/∂xᵢ` at `y` on `ℝᴺ`. -/
noncomputable def pd {N : ℕ} (i : Fin N) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fderiv ℝ g y (EuclideanSpace.single i 1)

/-- The operator of the source, `Δφ(x) + γ ∑_{i,j} (xᵢ xⱼ / |x|²) φ_{xᵢxⱼ}(x)`. -/
noncomputable def L {N : ℕ} (γ : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i, pd i (pd i φ) x + γ * ∑ i, ∑ j, x i * x j / ‖x‖ ^ 2 * pd i (pd j φ) x

/-- An exterior domain whose closure does not contain the origin: an open set with bounded
complement and `0 ∉ closure Ω`. Neither a smooth boundary nor connectedness is required. -/
def IsExterior {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ωᶜ ∧ (0 : EuclideanSpace ℝ (Fin N)) ∉ closure Ω

/-- `φ` is a solution of the problem of the source in `Ω` with parameters `γ` and `σ`: it is `C²` in
`Ω` and continuous on the closure, `Δφ + γ ∑ xᵢxⱼ/|x|² φ_{xᵢxⱼ} = 0` in `Ω`, `φ = 0` on `∂Ω`, and
`|x|^{σ+1} |∇φ(x)|` is bounded on `Ω`. -/
def IsSolution {N : ℕ} (γ σ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiffOn ℝ 2 φ Ω ∧ ContinuousOn φ (closure Ω) ∧
    (∀ x ∈ Ω, L γ φ x = 0) ∧ (∀ x ∈ frontier Ω, φ x = 0) ∧
    ∃ C : ℝ, ∀ x ∈ Ω, ‖x‖ ^ (σ + 1) * ‖gradient φ x‖ ≤ C

/-- Let `N ≥ 1` and `γ > -1`. If `σ > (N - 1)/(γ + 1) - 1`, then in every exterior domain the only
solution is zero. If `σ ≤ (N - 1)/(γ + 1) - 1`, then the complement of the closed unit ball, which is
an exterior domain, has a nonzero solution that is smooth on `ℝᴺ ∖ {0}`. -/
theorem main : ∀ (N : ℕ) (γ σ : ℝ), 1 ≤ N → -1 < γ →
    (((N : ℝ) - 1) / (γ + 1) - 1 < σ →
      ∀ Ω : Set (EuclideanSpace ℝ (Fin N)), IsExterior Ω →
        ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, IsSolution γ σ Ω φ → ∀ x ∈ Ω, φ x = 0) ∧
    (σ ≤ ((N : ℝ) - 1) / (γ + 1) - 1 →
      IsExterior {x : EuclideanSpace ℝ (Fin N) | 1 < ‖x‖} ∧
      ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ {0}ᶜ ∧
        IsSolution γ σ {x | 1 < ‖x‖} φ ∧ ∃ x, 1 < ‖x‖ ∧ φ x ≠ 0) := by sorry

end OMA.S_mo_420024_c2
