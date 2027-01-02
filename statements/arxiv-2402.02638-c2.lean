-- corrects: arxiv-2402.02638
import Mathlib

/-!
# Matrix Mittag-Leffler functions and multi-order fractional ODE systems

Source: https://arxiv.org/abs/2402.02638
(Sabir Umarov, *Representations of solutions of time-fractional multi-order
systems of differential-operator equations*, `System_General_m.tex`.)

Corrects `statements/arxiv-2402.02638.lean` (PR #140987, @unbowedgod; parent
proof PR #210706, @faddat; flagged 2026-12-13), which states only the scalar
similarity property `E_{β,ν}(M J M⁻¹) = M E_{β,ν}(J) M⁻¹` of Theorem 2.4(1).
This edition preserves that parent statement verbatim as its first conjunct and
states the core finite-dimensional analytic results of the paper:

1. Parent Theorem 2.4(1) (`thm_gen`, part 1) similarity formula verbatim.
2. Entireness of `mlScalar β ν`, entrywise summability of `mittagLeffler β ν Z`,
   and Theorem 2.4(2) (`thm_gen`, eq. `LT`) Laplace transform formula
   `∫_{t>0} e^{-st} t^{ν-1} E_{β,ν}(t^β Z) dt = s^{β-ν} (s^β I - Z)⁻¹` together
   with `IsUnit (s^β I - Z)` and entrywise integrability whenever
   `∀ i, ∑ j, ‖Z i j‖ < s^β` (the `ℓ^∞` operator-norm disk).
3. Riemann-Liouville fractional integral `rlInt` semigroup law
   `J^α (J^β f) = J^{α+β} f` and power rule
   `J^β (t^{γ-1}) = (Γ(γ) / Γ(γ+β)) t^{γ+β-1}` for all `α, β, γ > 0`, `t > 0`.
4. Lemma 1 (`lemma_1`, parts (a) and (b)) for all `0 < β₁ < β₂`, `ν > 0`,
   `μ : ℂ`, `k : ℕ`, `t > 0`, restoring the omitted `t^{ν-1}` factor on the
   right-hand side of eqs. `rel_new` and `rel_new+`.
5. Lemma 2 (`lemma_2`, parts (i) and (ii)) for all `β₁, β₂, ν > 0`,
   `μ₁, μ₂ : ℂ`, `t > 0`, stated as exact operator identities for
   `I - μ₂ J^{β₂}` without an unformalized inverse operator.
6. Commensurate `m × m` fractional linear systems (`0 < β ≤ 1`, all `m : ℕ`):
   continuity, initial value, Volterra existence and uniqueness for the Caputo
   Cauchy problem `u = Φ + J^β (Z u + h)`, genuine Caputo derivative equation
   `D_*^β u = Z u` for the homogeneous solution, and Riemann-Liouville Volterra
   existence together with `J^{1-β} [t^{β-1} E_{β,β}(t^β Z) Ψ](t) = E_{β,1}(t^β Z) Ψ`
   (tending to `Ψ` as `t → 0⁺`) for `0 < β < 1`.
7. Arbitrary incommensurate multi-order `m = 2` lower-triangular Caputo systems
   (`thm_m=21`) for any `β₁, β₂ ∈ (0, 1]` (not necessarily rational), including
   existence, continuity, initial values, and uniqueness.
8. Arbitrary incommensurate multi-order `m = 2` lower-triangular
   Riemann-Liouville systems (`thm_m=721`) for any `β₁, β₂ ∈ (0, 1]`, restoring
   the missing second index `β₁` in eq. `m=721` (which prints `E_{β₁}` in place
   of `E_{β₁,β₁}`) and writing constant `f₂₁` rather than `f₂₁(t, z)`.

Noted source typos in `System_General_m.tex`: Definition `def_MVML` prints
`n Γ(β_m + ν_m)` for `Γ(n β_m + ν_m)`; Lemma 1 omits `t^{ν-1}` on the RHS of
eqs. `rel_new` and `rel_new+` and prints `s^{β₂ - β₂}` in the proof of (b);
the proof of Lemma 2(i) drops `t^{β₁-1}` in the displayed line; eq. `m=721`
omits the second index `β₁` on `E_{β₁,β₁}` and writes `f₂₁(t, z)`.

Not covered: infinite-dimensional operator calculus `f(A)` and function spaces
`X_{A,G}` / `Exp_{A,G}` and their duals, the general `m = 2` system with
`f₁₂ ≠ 0` (`thm_m=20`, `thm_m=270`), general `m ≥ 2` incommensurate multi-index
series (`thm_001`), rational reduction `Repr_2(b)`, and non-scalar
vector-indexed Mittag-Leffler functions.

Parent statement credit: @unbowedgod (PR #140987); prior proof PR #210706
(@faddat).
Credit: @yhay81
-/

namespace OMA.S_arxiv_2402_02638_c2

/-- Matrix-valued two-parameter Mittag-Leffler function `E_{β,ν}(Z)`. -/
noncomputable def mittagLeffler {m : ℕ} (β ν : ℝ)
    (Z : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ∑' n : ℕ, (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ • Z ^ n

/-- Scalar two-parameter Mittag-Leffler function `E_{β,ν}(z)`. -/
noncomputable def mlScalar (β ν : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / Complex.Gamma (↑((n : ℝ) * β + ν))

/-- Weighted scalar Mittag-Leffler kernel `t^{ν-1} E_{β,ν}(μ t^β)` on `t > 0`. -/
noncomputable def mlFun (β ν : ℝ) (μ : ℂ) (t : ℝ) : ℂ :=
  ((t ^ (ν - 1) : ℝ) : ℂ) * mlScalar β ν (((t ^ β : ℝ) : ℂ) * μ)

/-- Weighted matrix Mittag-Leffler kernel `t^{ν-1} E_{β,ν}(t^β Z)` on `t > 0`. -/
noncomputable def matKernel {m : ℕ} (β ν : ℝ)
    (Z : Matrix (Fin m) (Fin m) ℂ) (t : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  ((t ^ (ν - 1) : ℝ) : ℂ) • mittagLeffler β ν (((t ^ β : ℝ) : ℂ) • Z)

/-- Riemann-Liouville fractional integral `J^β f (t)` (with `J^0 = id`). -/
noncomputable def rlInt (β : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  if β = 0 then f t
  else (Complex.Gamma (β : ℂ))⁻¹ *
    ∫ τ in (0 : ℝ)..t, (((t - τ) ^ (β - 1) : ℝ) : ℂ) * f τ

/-- Laplace convolution `(f * g)(t) = ∫_0^t f(τ) g(t - τ) dτ`. -/
noncomputable def volConv (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ τ in (0 : ℝ)..t, f τ * g (t - τ)

/-- The operator `(I - μ J^β) f`. -/
noncomputable def mlOp (β : ℝ) (μ : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  f t - μ * rlInt β f t

/-- The operator `(J^{β₂ - β₁} - μ J^{β₂}) f`. -/
noncomputable def mlOpDiff (β₁ β₂ : ℝ) (μ : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  rlInt (β₂ - β₁) f t - μ * rlInt β₂ f t

/-- Caputo fractional derivative `D_*^β f (t)` for `0 < β ≤ 1`. -/
noncomputable def caputoDeriv (β : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  if β = 1 then deriv f t
  else deriv (fun s => rlInt (1 - β) (fun τ => f τ - f 0) s) t

theorem main :
    (∀ {m : ℕ} (β ν : ℝ) (_hβ : 0 < β) (_hβ₁ : β ≤ 1) (_hν : 0 < ν)
      (M : (Matrix (Fin m) (Fin m) ℂ)ˣ) (J Z : Matrix (Fin m) (Fin m) ℂ)
      (_hZ : Z = (M : Matrix (Fin m) (Fin m) ℂ) * J * (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ)),
      mittagLeffler β ν Z =
        (M : Matrix (Fin m) (Fin m) ℂ) * mittagLeffler β ν J *
          (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ)) ∧
    ((∀ (β ν : ℝ), 0 < β → 0 < ν → Differentiable ℂ (mlScalar β ν)) ∧
     (∀ {m : ℕ} (β ν : ℝ), 0 < β → 0 < ν → ∀ (Z : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m),
       Summable (fun n : ℕ => ((Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ • Z ^ n) i j)) ∧
     (∀ {m : ℕ} (β ν : ℝ), 0 < β → β ≤ 1 → 0 < ν →
       ∀ (Z : Matrix (Fin m) (Fin m) ℂ) (s : ℝ), 0 < s →
         (∀ i : Fin m, ∑ j : Fin m, ‖Z i j‖ < s ^ β) →
         IsUnit (((s ^ β : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - Z) ∧
         (∀ i j : Fin m,
           MeasureTheory.IntegrableOn
             (fun t : ℝ => Complex.exp (-((s * t : ℝ) : ℂ)) * matKernel β ν Z t i j)
             (Set.Ioi 0)) ∧
         (∀ i j : Fin m,
           (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((s * t : ℝ) : ℂ)) * matKernel β ν Z t i j) =
             (((s ^ (β - ν) : ℝ) : ℂ) •
               (((s ^ β : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - Z)⁻¹) i j))) ∧
    ((∀ (β γ t : ℝ), 0 < β → 0 < γ → 0 < t →
       rlInt β (fun τ => ((τ ^ (γ - 1) : ℝ) : ℂ)) t =
         (Complex.Gamma (γ : ℂ) / Complex.Gamma ((γ + β : ℝ) : ℂ)) *
           ((t ^ (γ + β - 1) : ℝ) : ℂ)) ∧
     (∀ (α β t : ℝ) (f : ℝ → ℂ), 0 < α → 0 < β → 0 < t →
       ContinuousOn f (Set.Icc 0 t) →
       rlInt α (rlInt β f) t = rlInt (α + β) f t)) ∧
    (∀ (β₁ β₂ ν : ℝ) (μ : ℂ) (k : ℕ) (t : ℝ),
      0 < β₁ → β₁ < β₂ → 0 < ν → 0 < t →
      (mlOp β₁ μ)^[k]
        (fun r => ((r ^ (k * β₁ + ν - 1) / (k.factorial : ℝ) : ℝ) : ℂ) *
          iteratedDeriv k (mlScalar β₁ ν) (((r ^ β₁ : ℝ) : ℂ) * μ)) t =
        rlInt (k * β₁) (mlFun β₁ ν μ) t ∧
      (mlOpDiff β₁ β₂ μ)^[k]
        (fun r => ((r ^ (k * β₁ + ν - 1) / (k.factorial : ℝ) : ℝ) : ℂ) *
          iteratedDeriv k (mlScalar β₁ ν) (((r ^ β₁ : ℝ) : ℂ) * μ)) t =
        rlInt (k * β₂) (mlFun β₁ ν μ) t) ∧
    (∀ (β₁ β₂ ν : ℝ) (μ₁ μ₂ : ℂ) (t : ℝ),
      0 < β₁ → 0 < β₂ → 0 < ν → 0 < t →
      mlOp β₂ μ₂ (mlFun β₂ ν μ₂) t =
        mlFun β₁ ν μ₁ t - μ₁ * rlInt ν (mlFun β₁ β₁ μ₁) t ∧
      mlOp β₂ μ₂ (volConv (mlFun β₁ ν μ₁) (mlFun β₂ β₂ μ₂)) t =
        rlInt β₂ (mlFun β₁ ν μ₁) t) ∧
    (∀ {m : ℕ} (β : ℝ), 0 < β → β ≤ 1 →
      ∀ (Z : Matrix (Fin m) (Fin m) ℂ) (Φ : Fin m → ℂ) (h : ℝ → Fin m → ℂ),
        ContinuousOn h (Set.Ici 0) →
        let u : ℝ → Fin m → ℂ := fun t =>
          (mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z)).mulVec Φ +
            fun i => ∫ τ in (0 : ℝ)..t, (matKernel β β Z (t - τ)).mulVec (h τ) i
        ContinuousOn u (Set.Ici 0) ∧
        u 0 = Φ ∧
        (∀ t : ℝ, 0 < t → ∀ i : Fin m,
          u t i = Φ i + rlInt β (fun τ => Z.mulVec (u τ) i + h τ i) t) ∧
        (∀ w : ℝ → Fin m → ℂ, ContinuousOn w (Set.Ici 0) →
          (∀ t : ℝ, 0 < t → ∀ i : Fin m,
            w t i = Φ i + rlInt β (fun τ => Z.mulVec (w τ) i + h τ i) t) →
          ∀ t : ℝ, 0 ≤ t → w t = u t) ∧
        (∀ t : ℝ, 0 < t → ∀ i : Fin m,
          caputoDeriv β (fun s => (mittagLeffler β 1 (((s ^ β : ℝ) : ℂ) • Z)).mulVec Φ i) t =
            Z.mulVec ((mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z)).mulVec Φ) i) ∧
        let v : ℝ → Fin m → ℂ := fun t =>
          (matKernel β β Z t).mulVec Φ +
            fun i => ∫ τ in (0 : ℝ)..t, (matKernel β β Z (t - τ)).mulVec (h τ) i
        (∀ t : ℝ, 0 < t → ∀ i : Fin m,
          v t i = ((t ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) * Φ i +
            rlInt β (fun τ => Z.mulVec (v τ) i + h τ i) t) ∧
        (β < 1 →
          (∀ t : ℝ, 0 < t → ∀ i : Fin m,
            rlInt (1 - β) (fun s => (matKernel β β Z s).mulVec Φ i) t =
              (mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z)).mulVec Φ i) ∧
          (∀ i : Fin m,
            Filter.Tendsto (fun t : ℝ => rlInt (1 - β) (fun s => (matKernel β β Z s).mulVec Φ i) t)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (Φ i))))) ∧
    (∀ (β₁ β₂ : ℝ), 0 < β₁ → β₁ ≤ 1 → 0 < β₂ → β₂ ≤ 1 →
      ∀ (f₁₁ f₂₁ f₂₂ Φ₁ Φ₂ : ℂ) (g₁ g₂ : ℝ → ℂ),
        ContinuousOn g₁ (Set.Ici 0) → ContinuousOn g₂ (Set.Ici 0) →
        let S₁₁ := mlFun β₁ 1 f₁₁
        let S₂₂ := mlFun β₂ 1 f₂₂
        let s₁₁ := mlFun β₁ β₁ f₁₁
        let s₂₂ := mlFun β₂ β₂ f₂₂
        let S₂₁ := fun t => f₂₁ * volConv S₁₁ s₂₂ t
        let s₂₁ := fun t => f₂₁ * volConv s₁₁ s₂₂ t
        let u₁ := fun t => S₁₁ t * Φ₁ + volConv s₁₁ g₁ t
        let u₂ := fun t => S₂₁ t * Φ₁ + S₂₂ t * Φ₂ + volConv s₂₁ g₁ t + volConv s₂₂ g₂ t
        ContinuousOn u₁ (Set.Ici 0) ∧ ContinuousOn u₂ (Set.Ici 0) ∧
        u₁ 0 = Φ₁ ∧ u₂ 0 = Φ₂ ∧
        (∀ t : ℝ, 0 < t →
          u₁ t = Φ₁ + rlInt β₁ (fun τ => f₁₁ * u₁ τ + g₁ τ) t ∧
          u₂ t = Φ₂ + rlInt β₂ (fun τ => f₂₁ * u₁ τ + f₂₂ * u₂ τ + g₂ τ) t) ∧
        (∀ w₁ w₂ : ℝ → ℂ, ContinuousOn w₁ (Set.Ici 0) → ContinuousOn w₂ (Set.Ici 0) →
          (∀ t : ℝ, 0 < t →
            w₁ t = Φ₁ + rlInt β₁ (fun τ => f₁₁ * w₁ τ + g₁ τ) t ∧
            w₂ t = Φ₂ + rlInt β₂ (fun τ => f₂₁ * w₁ τ + f₂₂ * w₂ τ + g₂ τ) t) →
          ∀ t : ℝ, 0 ≤ t → w₁ t = u₁ t ∧ w₂ t = u₂ t)) ∧
    (∀ (β₁ β₂ : ℝ), 0 < β₁ → β₁ ≤ 1 → 0 < β₂ → β₂ ≤ 1 →
      ∀ (f₁₁ f₂₁ f₂₂ Ψ₁ Ψ₂ : ℂ) (h₁ h₂ : ℝ → ℂ),
        ContinuousOn h₁ (Set.Ici 0) → ContinuousOn h₂ (Set.Ici 0) →
        let s₁₁ := mlFun β₁ β₁ f₁₁
        let s₂₂ := mlFun β₂ β₂ f₂₂
        let s₂₁ := fun t => f₂₁ * volConv s₁₁ s₂₂ t
        let v₁ := fun t => s₁₁ t * Ψ₁ + volConv s₁₁ h₁ t
        let v₂ := fun t => s₂₁ t * Ψ₁ + s₂₂ t * Ψ₂ + volConv s₂₁ h₁ t + volConv s₂₂ h₂ t
        ∀ t : ℝ, 0 < t →
          v₁ t = ((t ^ (β₁ - 1) / Real.Gamma β₁ : ℝ) : ℂ) * Ψ₁ +
            rlInt β₁ (fun τ => f₁₁ * v₁ τ + h₁ τ) t ∧
          v₂ t = ((t ^ (β₂ - 1) / Real.Gamma β₂ : ℝ) : ℂ) * Ψ₂ +
            rlInt β₂ (fun τ => f₂₁ * v₁ τ + f₂₂ * v₂ τ + h₂ τ) t) := by
  sorry

end OMA.S_arxiv_2402_02638_c2
