-- corrects: mo-451077
import Mathlib

/-!
Discrete approximation of continuous determinantal point processes, https://mathoverflow.net/questions/451077
Credit: @pankajarm
The proposed heuristic (draw `m` iid points from `μ`, then sample a discrete DPP on them) is consistent for
L-ensembles with a finite-rank kernel `L(x,y) = ∑ r, φ r x * φ r y`, `φ r` in `L²(μ)`. The discrete process on the
cloud is the L-ensemble with matrix `L(x i, x j) / m`; the continuous one has density proportional to
`det L(x₁..x_k) / k!` with respect to `μ^k`. For every measurable `h : S → [0,1]` the generating functional
`E ∏_{x ∈ X} h x` of the discrete process converges to that of the continuous process, both for almost every cloud and
after averaging over the cloud (`h = 1_{Bᶜ}` gives the probability that `X` misses `B`).
This is a partial answer: determinantal processes that are not L-ensembles (e.g. projection kernels `K`), the formula
relating `L` to the question's correlation kernel `K`, infinite-rank kernels, and a rate of convergence are not covered.
-/

namespace OMA.S_mo_451077_c2

open MeasureTheory Filter Topology

/-- The finite-rank positive semidefinite kernel with features `φ`. -/
def kern {S : Type} {d : ℕ} (φ : Fin d → S → ℝ) (x y : S) : ℝ := ∑ r, φ r x * φ r y

/-- `h`-weighted sum over all subsets `A` of the first `m` cloud points of the L-ensemble weights `det (L_A / m)`. -/
noncomputable def cloudSum {S : Type} {d : ℕ} (φ : Fin d → S → ℝ) (h : S → ℝ) (m : ℕ) (x : ℕ → S) : ℝ :=
  ∑ A : Finset (Fin m), (∏ i ∈ A, h (x i)) *
    (Matrix.of fun i j : A => kern φ (x i.1) (x j.1) / m).det

/-- `h`-weighted total mass of the continuous L-ensemble: `∑ k, (1/k!) ∫ ∏ h (x i) * det L(x i, x j) dμ^k`. -/
noncomputable def contSum {S : Type} [MeasurableSpace S] {d : ℕ} (μ : Measure S) (φ : Fin d → S → ℝ)
    (h : S → ℝ) : ℝ :=
  ∑' k : ℕ, (∫ x : Fin k → S, (∏ i, h (x i)) * (Matrix.of fun i j => kern φ (x i) (x j)).det
    ∂(Measure.pi fun _ => μ)) / (k.factorial : ℝ)

/-- `E ∏_{x ∈ X} h x` for the discrete L-ensemble on the first `m` points of the cloud `x`. -/
noncomputable def cloudGF {S : Type} {d : ℕ} (φ : Fin d → S → ℝ) (h : S → ℝ) (m : ℕ) (x : ℕ → S) : ℝ :=
  cloudSum φ h m x / cloudSum φ (fun _ => 1) m x

/-- `E ∏_{x ∈ X} h x` for the continuous L-ensemble. -/
noncomputable def contGF {S : Type} [MeasurableSpace S] {d : ℕ} (μ : Measure S) (φ : Fin d → S → ℝ)
    (h : S → ℝ) : ℝ :=
  contSum μ φ h / contSum μ φ (fun _ => 1)

theorem main : ∀ (S : Type) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] (d : ℕ)
    (φ : Fin d → S → ℝ), (∀ r, Measurable (φ r)) → (∀ r, MemLp (φ r) 2 μ) →
    ∀ h : S → ℝ, Measurable h → (∀ s, 0 ≤ h s ∧ h s ≤ 1) →
      (∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => μ),
        Tendsto (fun m => cloudGF φ h m x) atTop (𝓝 (contGF μ φ h))) ∧
      Tendsto (fun m => ∫ x, cloudGF φ h m x ∂(Measure.infinitePi fun _ : ℕ => μ)) atTop
        (𝓝 (contGF μ φ h)) := by sorry

end OMA.S_mo_451077_c2
