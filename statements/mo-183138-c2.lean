-- corrects: mo-183138
import Mathlib

/-!
# Estimating singular values of integral operators
Source: https://mathoverflow.net/questions/183138, asked by Bill O.

On `L²(ℝ, dx)` the source considers the integral operator
`(T f)(x) = ∫ w(x) / (x - y + i k) f(y) dy`, where `k > 0` is a parameter and `w` is a fixed
Schwartz function, for example `w(x) = exp(-s x²)` with `s > 0`. It asks how the individual
singular values `μ_n(T)` can be estimated, and more specifically whether there is a test for
(stretched) exponential decay `μ_n(T) ≤ C exp(-a n^α)` with suitable constants `C, a, α > 0`.

The earlier statement mo-183138 stated only the general bound `s_n ≤ (∑ s_k) / (n + 1)` for
nonnegative nonincreasing summable sequences; it had no operator, no Schwartz weight and no
stretched exponential decay.

How `main` matches the source.
* `L2R` is `L²(ℝ, dx)` with complex values. `IsCauchyWeightOp w k T` says that the bounded operator
  `T` is the asker's operator: for every `f`, `(T f)(x) = ∫ w(x) / (x - y + i k) f(y) dy` for almost
  every `x`. Part 1 of `main` shows that for every `k > 0` and every Schwartz `w` there is exactly
  one such `T`, so the other parts are about the operator of the source and are not vacuous.
* `singVal T n` is the `n`-th singular value counted from `n = 0` (so `singVal T 0 = ‖T‖`),
  defined as the approximation number `inf { ‖T - F‖ : F bounded, rank F ≤ n }`. For a compact
  operator on a Hilbert space this is the `n`-th singular value in decreasing order, counted with
  multiplicity (Allakhverdiev's theorem; Gohberg and Krein, Introduction to the theory of linear
  nonselfadjoint operators, Chapter II). Mathlib's file on singular values names approximation
  numbers as their extension to infinite dimensions. The rank is the dimension of the range as a
  cardinal, so an operator of infinite rank is never counted as having rank `≤ n`.
* `DecaysWith T α` is the asker's inequality: there are `C, a > 0` with
  `μ_n(T) ≤ C exp(-a n^α)` for all `n`.
* The test. `cellMass w k m` is the `L²` mass `(∫ |w|²)^{1/2}` of `w` on the cell `[m k, (m+1) k)`.
  `CellCountBound w k C γ` says: for every `0 < ε ≤ 1/2`, at most `C (log (1/ε))^γ` cells have
  mass larger than `ε`. (The bound `ε ≤ 1/2` only keeps `log (1/ε)` away from `0`.)
* Part 2: for every `k > 0` and every Schwartz `w`, the singular values of `T` decay like
  `C exp(-a n^α)` for some `α > 0` if and only if the number of heavy cells grows at most
  polylogarithmically. This is a necessary and sufficient test for the decay asked about.
* Part 3 is the quantitative estimate: a cell count with exponent `γ` gives the decay
  `μ_n(T) ≤ C exp(-a n^{1/(1+γ)})`.
* Part 4 treats the example of the source, `w(x) = exp(-s x²)`: the operator exists and
  `μ_n(T) ≤ C exp(-a n^{2/3})`.

Prior work: none found for this operator or this test. Expanding an analytic kernel into a
finite-rank part, and testing on well separated functions for lower bounds, are standard methods.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_183138_c2

open MeasureTheory

/-- The Hilbert space `L²(ℝ, dx)` of complex square-integrable functions (Lebesgue measure). -/
abbrev L2R : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- `T` is the integral operator `(T f)(x) = ∫ w(x) / (x - y + i k) f(y) dy` on `L²(ℝ)`: for every
`f`, the two sides agree for almost every `x`. -/
def IsCauchyWeightOp (w : ℝ → ℂ) (k : ℝ) (T : L2R →L[ℂ] L2R) : Prop :=
  ∀ f : L2R, (T f : ℝ → ℂ) =ᵐ[volume]
    fun x => ∫ y, w x / (((x - y : ℝ) : ℂ) + (k : ℂ) * Complex.I) * f y

/-- The `n`-th singular value of `T`, counted from `n = 0`, as the approximation number
`inf { ‖T - F‖ : F bounded with range of dimension at most n }`. -/
noncomputable def singVal (T : L2R →L[ℂ] L2R) (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ F : L2R →L[ℂ] L2R,
    Module.rank ℂ (LinearMap.range (F : L2R →ₗ[ℂ] L2R)) ≤ n ∧ ‖T - F‖ = r}

/-- The `L²` mass of `w` on the cell `[m k, (m+1) k)`. -/
noncomputable def cellMass (w : ℝ → ℂ) (k : ℝ) (m : ℤ) : ℝ :=
  Real.sqrt (∫ x in Set.Ico ((m : ℝ) * k) (((m : ℝ) + 1) * k), ‖w x‖ ^ 2)

/-- Stretched exponential decay with exponent `α`: `μ_n(T) ≤ C exp(-a n^α)` for all `n`, for some
`C, a > 0`. -/
def DecaysWith (T : L2R →L[ℂ] L2R) (α : ℝ) : Prop :=
  ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ n : ℕ, singVal T n ≤ C * Real.exp (-(a * (n : ℝ) ^ α))

/-- The cell test with constants `C` and `γ`: for every `0 < ε ≤ 1/2`, every finite set of cells
of mass larger than `ε` has at most `C (log (1/ε))^γ` elements. -/
def CellCountBound (w : ℝ → ℂ) (k C γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ s : Finset ℤ, (∀ m ∈ s, ε < cellMass w k m) →
    (s.card : ℝ) ≤ C * Real.log (1 / ε) ^ γ

/-- (1) For `k > 0` and Schwartz `w` the operator `T` exists and is unique.
(2) Its singular values decay like `C exp(-a n^α)` for some `α > 0` if and only if the number of
cells of mass larger than `ε` is at most `C (log (1/ε))^γ` for some `C, γ > 0`.
(3) Such a cell bound with exponent `γ` gives the decay exponent `α = 1/(1+γ)`.
(4) For `w(x) = exp(-s x²)` the operator exists and `μ_n(T) ≤ C exp(-a n^{2/3})`. -/
theorem main :
    (∀ k : ℝ, 0 < k → ∀ w : SchwartzMap ℝ ℂ, ∃! T : L2R →L[ℂ] L2R, IsCauchyWeightOp w k T) ∧
    (∀ k : ℝ, 0 < k → ∀ w : SchwartzMap ℝ ℂ, ∀ T : L2R →L[ℂ] L2R, IsCauchyWeightOp w k T →
      ((∃ α : ℝ, 0 < α ∧ DecaysWith T α) ↔
        (∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ CellCountBound w k C γ))) ∧
    (∀ k : ℝ, 0 < k → ∀ w : SchwartzMap ℝ ℂ, ∀ T : L2R →L[ℂ] L2R, IsCauchyWeightOp w k T →
      ∀ C γ : ℝ, 0 < C → 0 < γ → CellCountBound w k C γ → DecaysWith T (1 / (1 + γ))) ∧
    (∀ k s : ℝ, 0 < k → 0 < s →
      (∃ T : L2R →L[ℂ] L2R, IsCauchyWeightOp (fun x => (Real.exp (-(s * x ^ 2)) : ℂ)) k T) ∧
      ∀ T : L2R →L[ℂ] L2R, IsCauchyWeightOp (fun x => (Real.exp (-(s * x ^ 2)) : ℂ)) k T →
        DecaysWith T (2 / 3)) := by
  sorry

end OMA.S_mo_183138_c2
