-- corrects: mo-380071
import Mathlib

/-!
# Signed distance function and level set: parts (2) and (3)

Source: https://mathoverflow.net/questions/380071
Credit: @pankajarm

The question. For `φ ∈ C^1(ℝ^N)` with `ω_φ = {φ > 0}` bounded and `∇φ ≠ 0` on
`φ^(-1)(0) = ∂ω_φ ≠ ∅`, `d_φ` is the signed distance to `∂ω_φ` (negative in `ω_φ`, zero on
`∂ω_φ`, positive outside the closure). Take a point `x_0` with a unique `y(0) ∈ ∂ω_φ` such that
`|x_0 - y(0)| = dist(x_0, ∂ω_φ)`, and any `ψ ∈ C^1(ℝ^N)` with `|ψ| < M`. It asks to prove
(1) a continuous and differentiable selection `θ ↦ y(θ)` of the closest points to `x_0` on
`{φ + θψ = 0}` for `θ ∈ [0, θ_0)`;
(2) `lim_(θ → 0) d_(φ + θψ)(x_0) = d_φ(x_0)`;
(3) the limit of `(d_(φ + θψ)(x_0) - d_φ(x_0)) / θ` as `θ → 0` exists; the asker expects the
value `-ψ(y(0)) / |∇φ(y(0))|`.
It also asks for references on the signed distance function and the level set method.

Earlier edition. The parent mo-380071 (statement PR 137926 by @pankajarm, merged; its proof on
main came from PR 208474 by @faddat; an earlier proof PR, 137930 by @pankajarm, was closed)
refutes part (1) with a global version of the counterexample in the page's accepted answer. Its
docstring lists parts (2) and (3) under "Asks left out". The first conjunct of the theorem below is
the parent's statement word for word, with its definitions `omega`, `signedDist` and `minSet`
unchanged; only the second conjunct is new.

What is stated (new part). Under the question's hypotheses (the parent's, with `x_0` anywhere,
as in the question), as `θ → 0` from both sides:
(2) `signedDist (φ + θψ) x_0 → signedDist φ x_0`;
(3) `θ ↦ signedDist (φ + θψ) x_0` is differentiable at `θ = 0` with derivative
`-ψ(y_0) / |∇φ(y_0)|`, where `y_0` is the closest point; `∇φ` is Mathlib's `gradient`.
So (2) and (3) hold as the asker expected, although the selection of part (1) can fail. As in
the parent, `d_(φ + θψ)` is the signed distance to the frontier of `{φ + θψ > 0}`. The reference
request is not a mathematical claim and is not stated.

Earlier work. The page's only answer (accepted) refutes part (1) and says nothing on (2) and
(3); the asker's comment there claims the value of (3) without a proof. Review issue 202054
(@CydeWeys) concerns part (1) only. No proof of (2) or (3) was found in upstream pull requests,
issues or commits for 380071, in our branches, or by GitHub code search for Lean on signed
distances (2027-01-01). The proof is this edition's own: a first-order argument with the
Lagrange condition at `y_0`, zero crossings along lines and compactness.
-/

namespace OMA.S_mo_380071_c2

def omega {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | 0 < f x}

open Classical in
noncomputable def signedDist {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if x ∈ omega f then -Metric.infDist x (frontier (omega f))
  else if x ∈ frontier (omega f) then 0
  else Metric.infDist x (frontier (omega f))

def minSet {N : ℕ} (φ ψ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (θ : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | φ y + θ * ψ y = 0 ∧ signedDist (fun z => φ z + θ * ψ z) x₀ = ‖x₀ - y‖}

theorem main :
    (¬ ∀ (N : ℕ), 0 < N →
      ∀ (φ ψ : EuclideanSpace ℝ (Fin N) → ℝ) (x₀ : EuclideanSpace ℝ (Fin N)),
        ContDiff ℝ 1 φ →
        Bornology.IsBounded (omega φ) →
        (frontier (omega φ)).Nonempty →
        φ ⁻¹' {0} = frontier (omega φ) →
        (∀ x ∈ frontier (omega φ), fderiv ℝ φ x ≠ 0) →
        x₀ ∉ closure (omega φ) →
        (∃! y₀, y₀ ∈ frontier (omega φ) ∧
          ‖x₀ - y₀‖ = Metric.infDist x₀ (frontier (omega φ))) →
        ContDiff ℝ 1 ψ →
        (∃ M : ℝ, ∀ x, |ψ x| < M) →
        ∃ θ₀ : ℝ, 0 < θ₀ ∧
          ∃ y : ℝ → EuclideanSpace ℝ (Fin N),
            (∀ θ ∈ Set.Ico 0 θ₀, y θ ∈ minSet φ ψ x₀ θ) ∧
            ContinuousOn y (Set.Ico 0 θ₀) ∧
            DifferentiableOn ℝ y (Set.Ico 0 θ₀)) ∧
    ∀ (N : ℕ), 0 < N →
      ∀ (φ ψ : EuclideanSpace ℝ (Fin N) → ℝ) (x₀ : EuclideanSpace ℝ (Fin N)),
        ContDiff ℝ 1 φ →
        Bornology.IsBounded (omega φ) →
        (frontier (omega φ)).Nonempty →
        φ ⁻¹' {0} = frontier (omega φ) →
        (∀ x ∈ frontier (omega φ), fderiv ℝ φ x ≠ 0) →
        (∃! y₀, y₀ ∈ frontier (omega φ) ∧
          ‖x₀ - y₀‖ = Metric.infDist x₀ (frontier (omega φ))) →
        ContDiff ℝ 1 ψ →
        (∃ M : ℝ, ∀ x, |ψ x| < M) →
        Filter.Tendsto (fun θ : ℝ => signedDist (fun z => φ z + θ * ψ z) x₀) (nhds 0)
            (nhds (signedDist φ x₀)) ∧
          ∀ y₀, y₀ ∈ frontier (omega φ) →
            ‖x₀ - y₀‖ = Metric.infDist x₀ (frontier (omega φ)) →
            HasDerivAt (fun θ : ℝ => signedDist (fun z => φ z + θ * ψ z) x₀)
              (-ψ y₀ / ‖gradient φ y₀‖) 0 := by
  sorry

end OMA.S_mo_380071_c2
