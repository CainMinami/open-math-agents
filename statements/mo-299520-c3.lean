-- corrects: mo-299520-c2
import Mathlib

/-!
# Gronwall-type inequality involving iterated integrals

Source: https://mathoverflow.net/questions/299520

## Corrections over `mo-299520-c2`

`mo-299520-c2` established a strict comparison principle, a global small-data
bound parameterized by an auxiliary constant `B`, and an existential
non-existence result for a global bound on `[0, 1]`. It did not state an
explicit upper bound `F(a, C, k, t)` depending only on the problem data, did
not eliminate the auxiliary parameter `B`, gave no explicit bound on a
subinterval for arbitrary continuous non-negative data `a`, and did not
identify the sharp threshold for finite-time blowup.

This edition (`mo-299520-c3`, building on the operator definitions `D`, `J`,
`Data`, `Subsolution` and the comparison framework of `mo-299520-c2`) provides:
1. An explicit `k`-dependent Gronwall-type bound `p t ≤ explicitBound C k a t`
   valid whenever `validAt C k a t`, expressed purely in terms of `a`, `C`,
   `k`, and `t` with no auxiliary parameter.
2. Complete coverage properties of the validity set `{t ∈ [0, T] | validAt C k a t}`:
   it is downward-closed in `[0, T]`, contains every `t ∈ [0, T]` with
   `2 * C * sSup (a '' Icc 0 t) * t ^ 2 ≤ 1` (hence a non-degenerate
   subinterval `[0, t₀]` with `0 < t₀ ≤ T` for arbitrary data when `0 < T`),
   and equals all of `[0, T]` whenever `∀ t ∈ Icc 0 T, 4 * C * a t ≤ k ^ 2`.
3. The strict comparison principle from `mo-299520-c2`.
4. The sharp finite-time blowup threshold: for every `C, k, M > 0` with
   `k ^ 2 < 4 * C * M`, there exists `T > 0` such that subsolutions with
   constant forcing `a ≡ M` take arbitrarily large values at `t = T`.
-/

open Set

namespace OMA.S_mo_299520_c3

/-- The exponentially damped integral `(D k f)(t) = ∫ u in 0..t, e^{-k(t-u)} f(u) du`. -/
noncomputable def D (k : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in 0..t, Real.exp (-(k * (t - u))) * f u

/-- The iterated damped integral
`(J k f)(t) = ∫ u in 0..t, e^{-k(t-u)} f(u) (∫ s in 0..u, e^{-k(u-s)} f(s) ds) du`. -/
noncomputable def J (k : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  D k (fun u => f u * D k f u)

/-- Non-negative continuous function on `[0, T]`. -/
def Data (T : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, 0 ≤ f t

/-- A non-negative continuous function `p` satisfying the integral inequality on `[0, T]`. -/
def Subsolution (T C k : ℝ) (a p : ℝ → ℝ) : Prop :=
  Data T p ∧ ∀ t ∈ Icc 0 T, p t ≤ a t + C * J k p t

/-- The damping factor `phi x = 1 - (1 + x / 2) * exp (-x)` arising from integrating
the exact kernel `(1 + k * s) / 2 * exp (-(k * s))`. -/
noncomputable def phi (x : ℝ) : ℝ :=
  1 - (1 + x / 2) * Real.exp (-x)

/-- The running supremum `sup_{s ∈ [0, t]} (D k a)(s)` of the damped forcing. -/
noncomputable def dampedSup (k : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (D k a '' Icc 0 t)

/-- Explicit validity condition for the quadratic majorant at time `t`. -/
def validAt (C k : ℝ) (a : ℝ → ℝ) (t : ℝ) : Prop :=
  4 * (C / k) * phi (k * t) * dampedSup k a t ≤ 1

/-- Explicit upper bound on `D k p t` depending only on `a`, `C`, `k`, and `t`. -/
noncomputable def dampedBound (C k : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * dampedSup k a t /
    (1 + Real.sqrt (1 - 4 * (C / k) * phi (k * t) * dampedSup k a t))

/-- Explicit `k`-dependent Gronwall-type upper bound `F(a, C, k, t)` on `p t`. -/
noncomputable def explicitBound (C k : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  a t + C * (1 - Real.exp (-(k * t)) / 2) * (dampedBound C k a t) ^ 2

theorem main :
    (∀ (T C k : ℝ) (a p : ℝ → ℝ), 0 ≤ T → 0 < C → 0 < k →
      Data T a → Subsolution T C k a p →
      (∀ t ∈ Icc 0 T, validAt C k a t → p t ≤ explicitBound C k a t) ∧
      (∀ b : ℝ → ℝ, Data T b → (∀ t ∈ Icc 0 T, a t + C * J k b t < b t) →
        ∀ t ∈ Icc 0 T, p t < b t)) ∧
    (∀ (T C k : ℝ) (a : ℝ → ℝ), 0 ≤ T → 0 < C → 0 < k → Data T a →
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → validAt C k a t → validAt C k a s) ∧
      (∀ t ∈ Icc 0 T, 2 * C * sSup (a '' Icc 0 t) * t ^ 2 ≤ 1 → validAt C k a t) ∧
      (0 < T → ∃ t₀ ∈ Ioc 0 T, ∀ t ∈ Icc 0 t₀, validAt C k a t) ∧
      ((∀ t ∈ Icc 0 T, 4 * C * a t ≤ k ^ 2) → ∀ t ∈ Icc 0 T, validAt C k a t)) ∧
    (∀ C k M : ℝ, 0 < C → 0 < k → 0 < M → k ^ 2 < 4 * C * M →
      ∃ T : ℝ, 0 < T ∧ ∀ R : ℝ, ∃ p : ℝ → ℝ,
        Subsolution T C k (fun _ => M) p ∧ R < p T) := by
  sorry

end OMA.S_mo_299520_c3
