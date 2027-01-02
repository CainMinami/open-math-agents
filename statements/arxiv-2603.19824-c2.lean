-- corrects: arxiv-2603.19824
import Mathlib

/-!
# Quantitative inverse optimal spectral problem for Sturm-Liouville operators

Source: https://arxiv.org/abs/2603.19824
(He, Xia, and Zhang, *A dynamical system framework yielding quantitative inverse
spectral results for Sturm-Liouville operators*, corrected edition of
`arxiv-2603.19824`, whose `main` states only the qualitative existence result,
Theorem 2.1.)

Credit: @yhay81

This statement preserves the parent Theorem 2.1 verbatim as its first conjunct
and states the paper's quantitative dynamical-system characterization for
constant target potential `q₀ ∈ ℝ` and exponent `1 < p < ∞`:

1. Parent Theorem 2.1 verbatim: for all `p : ℝ≥0∞` with `1 < p`, all `m > 0`,
   all `q₀ ∈ L^p(0, 1)`, and all target eigenvalues `λ_* ∈ ℝ`, there exists a
   nearest potential `q ∈ L^p(0, 1)` with `m`-th Dirichlet eigenvalue `λ_*`.
2. Unique solvability of the period-integral equations defining `V₁`, `V₂`, `V₃`
   on their exact maximal positivity domains (fixing the domain typo
   `α ∈ (0, 1)` for `V₂` to `α ∈ (0, (λ_* - q₀)^((p-1)/2))`).
3. For `m = 1`, all `1 < p < ∞`, and all constants `q₀, λ_* ∈ ℝ`: global
   optimality and a.e. uniqueness (Theorem 3.12) of the critical-equation
   potential `q̂(x) = q₀ + ε |u(x)|^(2p* - 2)` with the exact sign `ε ∈ {-1, 0, 1}`
   (Theorems 2.2, 3.2, 3.3, 3.6) and exact `L^p` error `errZ p 1 (λ_* - q₀)`
   (Theorem 3.9, correcting the `λ_* = q₀` factor `(4m² / p*)^p` to the true
   `(4m² p*)^p` and restoring the missing outer `^(1/p)` exponent).
4. For all `m ≥ 1`, all `1 < p < ∞`, and all constants `q₀, λ_* ∈ ℝ`: existence
   of the `(1/m)`-anti-periodic critical solution `(y, z)` (Lemma 3.1) whose
   associated potential `q̂_m(x) = q₀ + ε |y(x)|^(2p* - 2)` has `m`-th Dirichlet
   eigenvalue `λ_*`, amplitude determined uniquely by `V₁`, `V₂`, `V₃` (or the
   `λ_* = q₀` closed form), and exact `L^p` error `errZ p m (λ_* - q₀)`.
5. Exact dilation relation: for all `1 < p < ∞`, `m ≥ 1`, and `x ∈ ℝ`,
   `errZ p m x = m² * errZ p 1 (x / m²)`.

Not covered: global optimality over non-periodic potentials for `m ≥ 2`, the
Jacobi elliptic function closed forms for `p = 2, m = 1` (Theorem 3.10),
non-constant target potentials in Section 3, and the applied sections.
-/

open MeasureTheory
open scoped ENNReal Classical

namespace OMA.S_arxiv_2603_19824_c2

abbrev unitInterval : Set ℝ := Set.Icc 0 1

noncomputable def unitMeasure : Measure ℝ := volume.restrict unitInterval

/-- The normalized Dirichlet solution in integral form, for an integrable potential. -/
def IsDirichletEigenvalue (q : ℝ → ℝ) (eigenvalue : ℝ) : Prop :=
  ∃ y z : ℝ → ℝ, ContinuousOn y unitInterval ∧ ContinuousOn z unitInterval ∧ y 1 = 0 ∧
    ∀ x ∈ unitInterval,
      y x = (∫ t in 0..x, z t) ∧
      z x = 1 + ∫ t in 0..x, (q t - eigenvalue) * y t

def IsNthDirichletEigenvalue (q : ℝ → ℝ) (m : ℕ) (eigenvalue : ℝ) : Prop :=
  let below := {t : ℝ | t < eigenvalue ∧ IsDirichletEigenvalue q t}
  IsDirichletEigenvalue q eigenvalue ∧ below.Finite ∧ below.ncard = m - 1

/-- Hölder conjugate exponent `p* = p / (p - 1)`. -/
noncomputable def conjExp (p : ℝ) : ℝ := p / (p - 1)

/-- Sign parameter `ε ∈ {-1, 0, 1}` for regime `x = λ_* - q₀` vs `m² π²`. -/
noncomputable def epsSign (m : ℕ) (x : ℝ) : ℝ :=
  if x > (m : ℝ) ^ 2 * Real.pi ^ 2 then 1
  else if x = (m : ℝ) ^ 2 * Real.pi ^ 2 then 0
  else -1

/-- Period integral `V₁` for `0 < c = λ_* - q₀ < m² π²`. -/
noncomputable def V1 (p c α : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (Real.sqrt ((1 - t ^ 2) +
      α ^ (2 * conjExp p - 2) / (conjExp p * c) * (1 - t ^ (2 * conjExp p))))⁻¹

/-- Error integral `U₁` for `0 < c = λ_* - q₀ < m² π²`. -/
noncomputable def U1 (p c α : ℝ) : ℝ :=
  α ^ (2 * conjExp p) * c ^ (-p) *
    ∫ t in (0 : ℝ)..1,
      t ^ (2 * conjExp p) /
        Real.sqrt ((1 - t ^ 2) +
          α ^ (2 * conjExp p - 2) / (conjExp p * c) * (1 - t ^ (2 * conjExp p)))

/-- Period integral `V₂` for `c = λ_* - q₀ > m² π²` on `0 < α < c^((p-1)/2)`. -/
noncomputable def V2 (p c α : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (Real.sqrt ((1 - t ^ 2) -
      α ^ (2 * conjExp p - 2) / (conjExp p * c) * (1 - t ^ (2 * conjExp p))))⁻¹

/-- Error integral `U₂` for `c = λ_* - q₀ > m² π²`. -/
noncomputable def U2 (p c α : ℝ) : ℝ :=
  α ^ (2 * conjExp p) * c ^ (-p) *
    ∫ t in (0 : ℝ)..1,
      t ^ (2 * conjExp p) /
        Real.sqrt ((1 - t ^ 2) -
          α ^ (2 * conjExp p - 2) / (conjExp p * c) * (1 - t ^ (2 * conjExp p)))

/-- Period integral `V₃` for `d = q₀ - λ_* > 0` on `α > (p* d)^((p-1)/2)`. -/
noncomputable def V3 (p d α : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (Real.sqrt (α ^ (2 * conjExp p - 2) / (conjExp p * d) * (1 - t ^ (2 * conjExp p)) -
      (1 - t ^ 2)))⁻¹

/-- Error integral `U₃` for `d = q₀ - λ_* > 0`. -/
noncomputable def U3 (p d α : ℝ) : ℝ :=
  α ^ (2 * conjExp p) * d ^ (-p) *
    ∫ t in (0 : ℝ)..1,
      t ^ (2 * conjExp p) /
        Real.sqrt (α ^ (2 * conjExp p - 2) / (conjExp p * d) * (1 - t ^ (2 * conjExp p)) -
          (1 - t ^ 2))

/-- Base integral `I₀(p) = ∫₀¹ (1 - t^(2p*))⁻¹/² dt` for the boundary case `λ_* = q₀`. -/
noncomputable def I0 (p : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ (2 * conjExp p)))⁻¹

/-- Base integral `I₁(p) = ∫₀¹ t^(2p*) (1 - t^(2p*))⁻¹/² dt` for `λ_* = q₀`. -/
noncomputable def I1 (p : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ (2 * conjExp p) / Real.sqrt (1 - t ^ (2 * conjExp p))

/-- Corrected quantitative `L^p` error function `errZ p m (λ_* - q₀)` across all 5 regimes
    (using `(4 m² p*)^p` at `λ_* = q₀`, correcting the paper's `(4 m² / p*)^p`). -/
noncomputable def errZ (p : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  if x > (m : ℝ) ^ 2 * Real.pi ^ 2 then
    if h : ∃ α ∈ Set.Ioo 0 (x ^ ((p - 1) / 2)), V2 p x α = Real.sqrt x / (2 * (m : ℝ)) then
      (2 * (m : ℝ) * x ^ (p - 1 / 2) * U2 p x (Classical.choose h)) ^ (1 / p)
    else 0
  else if x = (m : ℝ) ^ 2 * Real.pi ^ 2 then 0
  else if 0 < x then
    if h : ∃ α ∈ Set.Ioi 0, V1 p x α = Real.sqrt x / (2 * (m : ℝ)) then
      (2 * (m : ℝ) * x ^ (p - 1 / 2) * U1 p x (Classical.choose h)) ^ (1 / p)
    else 0
  else if x = 0 then
    ((4 * (m : ℝ) ^ 2 * conjExp p) ^ p * I0 p ^ (2 * p - 1) * I1 p) ^ (1 / p)
  else
    let d := -x
    if h : ∃ α ∈ Set.Ioi ((conjExp p * d) ^ ((p - 1) / 2)),
        V3 p d α = Real.sqrt d / (2 * (m : ℝ)) then
      (2 * (m : ℝ) * d ^ (p - 1 / 2) * U3 p d (Classical.choose h)) ^ (1 / p)
    else 0

theorem main :
    (∀ (p : ℝ≥0∞) (m : ℕ) (q₀ : ℝ → ℝ) (eigenvalue : ℝ),
      1 < p → 0 < m → MemLp q₀ p unitMeasure →
      ∃ q : ℝ → ℝ, MemLp q p unitMeasure ∧ IsNthDirichletEigenvalue q m eigenvalue ∧
        ∀ r : ℝ → ℝ, MemLp r p unitMeasure → IsNthDirichletEigenvalue r m eigenvalue →
          eLpNorm (q - q₀) p unitMeasure ≤ eLpNorm (r - q₀) p unitMeasure) ∧
    (∀ (p : ℝ) (m : ℕ) (x : ℝ), 1 < p → 0 < m →
      (x > (m : ℝ) ^ 2 * Real.pi ^ 2 →
        ∃! α : ℝ, α ∈ Set.Ioo 0 (x ^ ((p - 1) / 2)) ∧ V2 p x α = Real.sqrt x / (2 * (m : ℝ))) ∧
      (0 < x → x < (m : ℝ) ^ 2 * Real.pi ^ 2 →
        ∃! α : ℝ, α ∈ Set.Ioi 0 ∧ V1 p x α = Real.sqrt x / (2 * (m : ℝ))) ∧
      (x < 0 →
        ∃! α : ℝ, α ∈ Set.Ioi ((conjExp p * (-x)) ^ ((p - 1) / 2)) ∧
          V3 p (-x) α = Real.sqrt (-x) / (2 * (m : ℝ)))) ∧
    (∀ (p : ℝ) (q₀ eigenvalue : ℝ), 1 < p →
      ∃ y z : ℝ → ℝ,
        let eps := epsSign 1 (eigenvalue - q₀)
        let qhat : ℝ → ℝ := fun t => q₀ + eps * |y t| ^ (2 * conjExp p - 2)
        ContinuousOn y unitInterval ∧ ContinuousOn z unitInterval ∧
        y 0 = 0 ∧ y 1 = 0 ∧ (∀ t ∈ Set.Ioo 0 1, 0 < y t) ∧
        (∀ t ∈ unitInterval,
          y t = (∫ s in 0..t, z s) ∧
          z t = z 0 + ∫ s in 0..t, (qhat s - eigenvalue) * y s) ∧
        MemLp qhat (ENNReal.ofReal p) unitMeasure ∧
        IsNthDirichletEigenvalue qhat 1 eigenvalue ∧
        (eLpNorm (qhat - fun _ => q₀) (ENNReal.ofReal p) unitMeasure).toReal =
          errZ p 1 (eigenvalue - q₀) ∧
        (∀ r : ℝ → ℝ, MemLp r (ENNReal.ofReal p) unitMeasure →
          IsNthDirichletEigenvalue r 1 eigenvalue →
          eLpNorm (qhat - fun _ => q₀) (ENNReal.ofReal p) unitMeasure ≤
            eLpNorm (r - fun _ => q₀) (ENNReal.ofReal p) unitMeasure ∧
          (eLpNorm (qhat - fun _ => q₀) (ENNReal.ofReal p) unitMeasure =
            eLpNorm (r - fun _ => q₀) (ENNReal.ofReal p) unitMeasure →
            r =ᵐ[unitMeasure] qhat))) ∧
    (∀ (p : ℝ) (m : ℕ) (q₀ eigenvalue : ℝ), 1 < p → 0 < m →
      ∃ y z : ℝ → ℝ,
        let eps := epsSign m (eigenvalue - q₀)
        let qhat : ℝ → ℝ := fun t => q₀ + eps * |y t| ^ (2 * conjExp p - 2)
        let x := eigenvalue - q₀
        Continuous y ∧ Continuous z ∧ y 0 = 0 ∧ z 0 ≠ 0 ∧
        (∀ t : ℝ, y (t + 1 / (m : ℝ)) = -y t ∧ z (t + 1 / (m : ℝ)) = -z t) ∧
        (∀ t : ℝ,
          y t = (∫ s in 0..t, z s) ∧
          z t = z 0 + ∫ s in 0..t, (qhat s - eigenvalue) * y s) ∧
        MemLp qhat (ENNReal.ofReal p) unitMeasure ∧
        IsNthDirichletEigenvalue qhat m eigenvalue ∧
        (eLpNorm (qhat - fun _ => q₀) (ENNReal.ofReal p) unitMeasure).toReal =
          errZ p m x ∧
        (x > (m : ℝ) ^ 2 * Real.pi ^ 2 →
          V2 p x (sSup ((fun t => |y t|) '' unitInterval)) = Real.sqrt x / (2 * (m : ℝ))) ∧
        (0 < x → x < (m : ℝ) ^ 2 * Real.pi ^ 2 →
          V1 p x (sSup ((fun t => |y t|) '' unitInterval)) = Real.sqrt x / (2 * (m : ℝ))) ∧
        (x = 0 →
          sSup ((fun t => |y t|) '' unitInterval) =
            (2 * (m : ℝ) * Real.sqrt (conjExp p) * I0 p) ^ (p - 1)) ∧
        (x < 0 →
          V3 p (-x) (sSup ((fun t => |y t|) '' unitInterval)) = Real.sqrt (-x) / (2 * (m : ℝ)))) ∧
    (∀ (p : ℝ) (m : ℕ) (x : ℝ), 1 < p → 0 < m →
      errZ p m x = (m : ℝ) ^ 2 * errZ p 1 (x / (m : ℝ) ^ 2)) := by
  sorry

end OMA.S_arxiv_2603_19824_c2
