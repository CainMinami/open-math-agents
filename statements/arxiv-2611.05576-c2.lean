-- corrects: arxiv-2611.05576
import Mathlib

/-!
# Optimized Schwarz waveform relaxation: supremum, critical points, and Robin parameter asymptotics

Source: https://arxiv.org/abs/2611.05576
(Alejandro Alfonso Rodriguez, Martin J. Gander, and Felix Kwok,
*A First Closed-Form Robin Parameter for Optimized Schwarz Waveform Relaxation
as a Function of Iteration Count, Overlap, and Time Window Length*,
`swr-arxiv.tex`, Sections 3.2, 3.3, 4, and Appendix A.)

This corrected edition extends the parent statement on the admissibility
interval (3.6)--(3.9) to the paper's core analytical theorems on the rescaled
OSWR contraction exponent `M(r, p, ν) = sup_{x > √r} h(x, r, p, ν)` (where
`x > √r` avoids the `log 0` pole at `(x, r) = (p, p^2)` and agrees with
`sup_{x ≥ √r}` elsewhere, and where
`r = δ^2 r_orig`, `p = δ p_orig`, `x = δ x_orig`, and `ν = n δ^2 / T`):

- **(0) Parent statement verbatim:** the solution set of (3.6) with endpoints
  (3.7) and threshold (3.9).
- **(1) Lemma 3.1 (`lem:tangency`), Lemma 3.2, and Theorem 3.3 (`thm:M_prop`):**
  endpoint bounds `0 < r_- < p^2 < r_+` and `B / A ≤ r_-`; tangency of
  `H_0` and `Hhat` at `r_+` (and at `r_-` when `p ≥ √5`) and strict inequality
  `H_0 < Hhat` on `(r_-, r_+) \ {p^2}`; for `0 < p < √5`, inequality
  `Hhat(r_min) ≤ H_0(r_min)`, strict monotonicity of `Hhat - H_0` on
  `[r_min, r_-]`, and unique crossing `r^× ∈ (0, r_-]` (hence in `[r_min, r_-]`);
  the piecewise formula for `M(r, p, ν)` (attained as a maximum on `[√r, ∞)`),
  continuity on `[0, ∞)`, and `C^1` regularity on `(0, ∞)` for `p ≥ √5` and on
  `(0, ∞) \ {r^×}` for `0 < p < √5`.
- **(2) Section 3.3, Lemma 3.4 (`lem:H0crit`), and Lemma 3.5:** existence of a
  global minimizer `r_* ∈ (0, max (ν^2) r_+)` of `r ↦ M(r, p, ν)` on `[0, ∞)`;
  the exact five-case classification of critical points of `r ↦ H_0(r, p, ν)` on
  `(0, p^2) ∪ (p^2, ∞)` at the thresholds `ν_1 = p / F_p'(√r_-)` and
  `ν_2 = p / F_p'(√r_+)` (including uniqueness and local extremum / inflection
  character); and uniqueness (at most one critical point) of `r ↦ Hhat(r, p, ν)`
  on `[r_min, r_+] ∩ (0, ∞)`.
- **(3) Theorem 4.1:** for `P = max 4 (√8 ν)`, every `p > P` has strictly larger
  minimum value `min_r M(r, p, ν) > min_r M(r, P, ν)`, and the global minimum
  of `(p, r) ↦ M(r, p, ν)` over `[0, ∞) × [0, ∞)` is attained at some
  `p^* ∈ (0, P]` and `r^* ∈ (0, ∞)`.
- **(4) Section 4.1 and Theorem 4.2 (`thm:main_thm`, large-`ν` branch):** exact
  characterization of simultaneous critical points `(r, p)` of `Hhat` with
  `r ∈ [r_min, r_+] ∩ (0, ∞)` by `p^4 = ν^2 (p + 1)(p + 2)`,
  `r = ν^2 (1 + 1 / p)`, and `x_+ = ν (1 + 1 / p)`; uniqueness of the positive
  root `p_∞(ν)` for all `ν > 0`; and as `ν → +∞`, `p_∞(ν) ≥ √5`,
  `r_∞(ν) ∈ (r_-, r_+) \ {p_∞(ν)^2}` (so `H_0 < Hhat` and `M = Hhat`),
  `p_∞(ν) - (ν + 3 / 2) = O(ν^{-1})`, `r_∞(ν) - (ν^2 + ν) = O(1)`, and
  `Hhat(r_∞(ν), p_∞(ν), ν) + ν^2 + ν log(4 e ν) → -3 / 2`.
- **(5) Lemma 4.3 (`thm:equi_curve`), scaling limit, and Theorem 4.4:** for
  `0 < p < √5`, the equioscillation point `r^×(p)` satisfies
  `C_1 p^3 ≤ r^×(p) ≤ C_2 p^3` with `C_1 = (7 - 3√5) / 20` and
  `C_2 = (13 / 2 + 2√5)^2`; as `p → 0+`, `r^×(p) / p^3 → 1` and
  `x_+(r^×(p), p) / √p → 1`; and eventually as `ν → 0+`, `p ↦ H_0(r^×(p), p, ν)`
  attains a global minimum on `(0, √5)` at `(p_0(ν), r_0(ν))` with
  `p_0(ν) / ν^{2/5} → (2/3)^{2/5}` and
  `H_0(r_0(ν), p_0(ν), ν) / ν^{6/5} → -(10/3)(2/3)^{1/5}`.

Notes on source details (`swr-arxiv.tex`): Theorem 3.3 states `C^1` on `[0, ∞)`,
whereas `∂H_0/∂r → -∞` as `r → 0+`, so `C^1` is stated on `(0, ∞)` (resp.
`(0, ∞) \ {r^×}`); Section 3.3 prose writes `5` in place of `√5`; Lemma 3.5's
proof drops a factor of `4` in `4 X X''` without affecting `X'' < 0`; Appendix A
rounds `2 / (1 - a_max^2) = 12 + 4√5 ≈ 20.94427` to `20.9443` and
`(13/2 + 2√5)^2 ≈ 120.388` to `120.4`; Section 4.1 writes `O(ε^2)` inside `-ν^2(...)` (i.e. `O(1)`), sharpened here to
`-3/2 + o(1)`. In Lemma 3.5 and Section 4.1, `coeffB p < coeffA p * r` keeps
`x_+(r, p)` on the smooth branch `A r - B > 0`.

Not covered: the 1D heat-equation PDE and Laplace--Plancherel derivation of
Sections 2 and 3.1 motivating `h` and `M`; the small-`ν` critical point of
`Hhat` (`p_∞ ~ 2^{1/4} ν^{1/2}` where `Hhat < H_0`); the second-order
`K ν^{4/5}` coefficient and `O(ν^{6/5})` remainder in Theorem 4.4; global
optimality of the asymptotic branches `p_∞(ν)` and `p_0(ν)` over all `p > 0`
for finite `ν`; and the numerical experiments of Section 5.

Conventions: `Real.sqrt`, `Real.log`, `Real.exp`, `Real.rpow`, `sSup`,
`IsGreatest`, `IsMinOn`, `IsLocalMin`, `IsLocalMax`, `HasDerivAt`, `deriv`,
`ContDiffOn ℝ 1`, `Filter.Tendsto`, `nhds`, `nhdsWithin`, `Filter.atTop`,
and `Asymptotics.IsBigO`.

Credit: @yhay81.
-/

namespace OMA.S_arxiv_2611_05576_c2

/-- Coefficient `A(p) = 4p + 2p^2` from (3.3). -/
def coeffA (p : ℝ) : ℝ := 4 * p + 2 * p ^ 2

/-- Coefficient `B(p) = p^4 + 2p^3 - p^2` from (3.3). -/
def coeffB (p : ℝ) : ℝ := p ^ 4 + 2 * p ^ 3 - p ^ 2

/-- Lower endpoint `r_-(p)` from (3.7). -/
noncomputable def rMinus (p : ℝ) : ℝ :=
  p + coeffA p / 2 - Real.sqrt (coeffA p ^ 2 / 4 + coeffA p * p - coeffB p)

/-- Upper endpoint `r_+(p)` from (3.7). -/
noncomputable def rPlus (p : ℝ) : ℝ :=
  p + coeffA p / 2 + Real.sqrt (coeffA p ^ 2 / 4 + coeffA p * p - coeffB p)

/-- Threshold lower endpoint `r_min(p)` from (3.11). -/
noncomputable def rMin (p : ℝ) : ℝ :=
  if p < Real.sqrt 5 then max 0 (coeffB p / coeffA p) else rMinus p

/-- Upper critical frequency `x_+(r, p)` from (3.4). -/
noncomputable def xPlus (r p : ℝ) : ℝ :=
  Real.sqrt ((r + p + Real.sqrt (coeffA p * r - coeffB p)) / 2)

/-- Rescaled exponent function `h(x, r, p, ν)` from (3.1). -/
noncomputable def hFun (x r p ν : ℝ) : ℝ :=
  r - 2 * ν * x +
    ν * Real.log (((p - x) ^ 2 + x ^ 2 - r) / ((p + x) ^ 2 + x ^ 2 - r))

/-- Low-frequency branch `H_0(r, p, ν) = h(√r, r, p, ν)`. -/
noncomputable def H0 (r p ν : ℝ) : ℝ := hFun (Real.sqrt r) r p ν

/-- High-frequency branch `Hhat(r, p, ν) = h(x_+(r, p), r, p, ν)`. -/
noncomputable def Hhat (r p ν : ℝ) : ℝ := hFun (xPlus r p) r p ν

/-- Supremum exponent `M(r, p, ν) = sup_{x > √r} h(x, r, p, ν)` from (3.2).
Using `x > √r` avoids the `log 0` removable singularity at `(x, r) = (p, p^2)`
while leaving the supremum unchanged everywhere else by right-continuity. -/
noncomputable def MFun (r p ν : ℝ) : ℝ :=
  sSup ((fun x => hFun x r p ν) '' Set.Ioi (Real.sqrt r))

/-- Derivative `F_p'(z) = 4 p^2 z / (p^2 - z^2)^2` from Section 3.3. -/
noncomputable def FpDeriv (p z : ℝ) : ℝ :=
  4 * p ^ 2 * z / (p ^ 2 - z ^ 2) ^ 2

/-- Constant `C_1 = (7 - 3√5) / 20` from Appendix A. -/
noncomputable def constC1 : ℝ := (7 - 3 * Real.sqrt 5) / 20

/-- Constant `C_2 = (13/2 + 2√5)^2` sharpening `120.4` in Appendix A. -/
noncomputable def constC2 : ℝ := (13 / 2 + 2 * Real.sqrt 5) ^ 2

/-- Constant `C_3 = (10/3)(2/3)^{1/5}` from Theorem 4.2 and Theorem 4.4. -/
noncomputable def constC3 : ℝ := (10 / 3 : ℝ) * (2 / 3 : ℝ) ^ ((1 : ℝ) / 5)

/-- Rescaled critical-point relation `p^4 = ν^2 (p + 1)(p + 2)` from (4.5). -/
def IsStatP (ν p : ℝ) : Prop :=
  0 < p ∧ p ^ 4 = ν ^ 2 * (p + 1) * (p + 2)

/-- Equioscillation condition for `p ∈ (0, √5)` and `r ∈ [r_min(p), r_-(p)]`. -/
def IsEquiPoint (p r : ℝ) : Prop :=
  0 < p ∧ p < Real.sqrt 5 ∧ r ∈ Set.Icc (rMin p) (rMinus p) ∧ H0 r p 1 = Hhat r p 1

theorem main :
    -- (0) Parent statement verbatim (Section 3.2, (3.6)--(3.9))
    (∀ (p r : ℝ), 0 < p → 0 ≤ r →
      let A := 4 * p + 2 * p ^ 2
      let B := p ^ 4 + 2 * p ^ 3 - p ^ 2
      let Δ := A ^ 2 / 4 + A * p - B
      let lower := p + A / 2 - Real.sqrt Δ
      let upper := p + A / 2 + Real.sqrt Δ
      (0 ≤ A * r - B ∧ r - p ≤ Real.sqrt (A * r - B)) ↔
        if p < Real.sqrt 5 then B / A ≤ r ∧ r ≤ upper
        else lower ≤ r ∧ r ≤ upper) ∧
    -- (1) Lemma 3.1 (lem_tangency), Lemma 3.2, and Theorem 3.3 (thm_M_prop)
    (∀ (ν p : ℝ), 0 < ν → 0 < p →
      0 < rMinus p ∧ rMinus p < p ^ 2 ∧ p ^ 2 < rPlus p ∧
      coeffB p / coeffA p ≤ rMinus p ∧
      H0 (rPlus p) p ν = Hhat (rPlus p) p ν ∧
      deriv (fun r => H0 r p ν) (rPlus p) = deriv (fun r => Hhat r p ν) (rPlus p) ∧
      (Real.sqrt 5 ≤ p →
        H0 (rMinus p) p ν = Hhat (rMinus p) p ν ∧
        deriv (fun r => H0 r p ν) (rMinus p) = deriv (fun r => Hhat r p ν) (rMinus p)) ∧
      (∀ r ∈ Set.Ioo (rMinus p) (rPlus p), r ≠ p ^ 2 → H0 r p ν < Hhat r p ν) ∧
      (∀ r : ℝ, 0 ≤ r →
        if r = p ^ 2 then
          xPlus r p ∈ Set.Ioi (Real.sqrt r) ∧
          IsGreatest ((fun t => hFun t r p ν) '' Set.Ioi (Real.sqrt r)) (Hhat r p ν)
        else
          ∃ x ∈ Set.Ici (Real.sqrt r),
            IsGreatest ((fun t => hFun t r p ν) '' Set.Ici (Real.sqrt r)) (hFun x r p ν) ∧
            hFun x r p ν = MFun r p ν) ∧
      (Real.sqrt 5 ≤ p →
        (∀ r : ℝ, 0 ≤ r →
          MFun r p ν = if r ∈ Set.Icc (rMinus p) (rPlus p) then Hhat r p ν else H0 r p ν) ∧
        ContinuousOn (fun r => MFun r p ν) (Set.Ici 0) ∧
        ContDiffOn ℝ 1 (fun r => MFun r p ν) (Set.Ioi 0)) ∧
      (p < Real.sqrt 5 →
        Hhat (rMin p) p ν ≤ H0 (rMin p) p ν ∧
        StrictMonoOn (fun r => Hhat r p ν - H0 r p ν) (Set.Icc (rMin p) (rMinus p)) ∧
        ∃! rX : ℝ, rX ∈ Set.Icc (rMin p) (rMinus p) ∧ H0 rX p ν = Hhat rX p ν ∧
          0 < rX ∧
          (∀ r : ℝ, 0 ≤ r →
            MFun r p ν = if r ∈ Set.Icc rX (rPlus p) then Hhat r p ν else H0 r p ν) ∧
          ContinuousOn (fun r => MFun r p ν) (Set.Ici 0) ∧
          ContDiffOn ℝ 1 (fun r => MFun r p ν) (Set.Ioi 0 \ {rX}))) ∧
    -- (2) Section 3.3 global min in r, Lemma 3.4 (lem_H0crit), and Lemma 3.5
    (∀ (ν p : ℝ), 0 < ν → 0 < p →
      (∃ rStar ∈ Set.Ioo 0 (max (ν ^ 2) (rPlus p)),
        IsMinOn (fun r => MFun r p ν) (Set.Ici 0) rStar) ∧
      (let ν1 := p / FpDeriv p (Real.sqrt (rMinus p))
       let ν2 := p / FpDeriv p (Real.sqrt (rPlus p))
       ν1 < ν2 ∧
       (ν < ν1 →
         ∃ rLo rHi : ℝ,
           0 < rLo ∧ rLo < rMinus p ∧ rMinus p < rHi ∧ rHi < p ^ 2 ∧
           IsLocalMin (fun r => H0 r p ν) rLo ∧
           IsLocalMax (fun r => H0 r p ν) rHi ∧
           ∀ r : ℝ, 0 < r → r ≠ p ^ 2 →
             (deriv (fun t => H0 t p ν) r = 0 ↔ r = rLo ∨ r = rHi)) ∧
       (ν = ν1 →
         (∀ r : ℝ, 0 < r → r ≠ p ^ 2 →
           (deriv (fun t => H0 t p ν) r = 0 ↔ r = rMinus p)) ∧
         StrictAntiOn (fun r => H0 r p ν) (Set.Ioo 0 (p ^ 2))) ∧
       (ν1 < ν ∧ ν < ν2 →
         ∀ r : ℝ, 0 < r → r ≠ p ^ 2 → deriv (fun t => H0 t p ν) r ≠ 0) ∧
       (ν = ν2 →
         (∀ r : ℝ, 0 < r → r ≠ p ^ 2 →
           (deriv (fun t => H0 t p ν) r = 0 ↔ r = rPlus p)) ∧
         StrictMonoOn (fun r => H0 r p ν) (Set.Ioi (p ^ 2))) ∧
       (ν2 < ν →
         ∃ rHi rLo : ℝ,
           p ^ 2 < rHi ∧ rHi < rPlus p ∧ rPlus p < rLo ∧
           IsLocalMax (fun r => H0 r p ν) rHi ∧
           IsLocalMin (fun r => H0 r p ν) rLo ∧
           ∀ r : ℝ, 0 < r → r ≠ p ^ 2 →
             (deriv (fun t => H0 t p ν) r = 0 ↔ r = rHi ∨ r = rLo))) ∧
      (∀ r1 r2 : ℝ,
        r1 ∈ Set.Icc (rMin p) (rPlus p) → 0 < r1 → coeffB p < coeffA p * r1 →
        r2 ∈ Set.Icc (rMin p) (rPlus p) → 0 < r2 → coeffB p < coeffA p * r2 →
        HasDerivAt (fun r => Hhat r p ν) 0 r1 →
        HasDerivAt (fun r => Hhat r p ν) 0 r2 →
        r1 = r2)) ∧
    -- (3) Theorem 4.1 (bounded optimal Robin parameter and global attainment)
    (∀ ν : ℝ, 0 < ν →
      let P := max 4 (Real.sqrt 8 * ν)
      (∀ p : ℝ, P < p →
        ∀ rP : ℝ, 0 ≤ rP → IsMinOn (fun r => MFun r P ν) (Set.Ici 0) rP →
        ∀ rp : ℝ, 0 ≤ rp → IsMinOn (fun r => MFun r p ν) (Set.Ici 0) rp →
          MFun rP P ν < MFun rp p ν) ∧
      (∃ pStar ∈ Set.Ioc 0 P, ∃ rStar ∈ Set.Ioi 0,
        IsMinOn (fun r => MFun r pStar ν) (Set.Ici 0) rStar ∧
        ∀ p : ℝ, 0 ≤ p → ∀ r : ℝ, 0 ≤ r → MFun rStar pStar ν ≤ MFun r p ν)) ∧
    -- (4) Section 4.1 critical points of Hhat and Theorem 4.2 (large-ν branch)
    (∀ (ν p r : ℝ), 0 < ν → 0 < p → 0 < r → r ∈ Set.Icc (rMin p) (rPlus p) →
      coeffB p < coeffA p * r →
      ((HasDerivAt (fun t => Hhat t p ν) 0 r ∧ HasDerivAt (fun q => Hhat r q ν) 0 p) ↔
        (p ^ 4 = ν ^ 2 * (p + 1) * (p + 2) ∧ r = ν ^ 2 * (1 + 1 / p) ∧ xPlus r p = ν * (1 + 1 / p)))) ∧
    (∀ ν : ℝ, 0 < ν → ∃! p : ℝ, IsStatP ν p) ∧
    (∃ pInf : ℝ → ℝ,
      (∀ ν : ℝ, 0 < ν → IsStatP ν (pInf ν)) ∧
      (let rInf := fun ν => ν ^ 2 * (1 + 1 / pInf ν)
       (∀ᶠ ν in Filter.atTop,
         Real.sqrt 5 ≤ pInf ν ∧
         rInf ν ∈ Set.Ioo (rMinus (pInf ν)) (rPlus (pInf ν)) ∧
         rInf ν ≠ pInf ν ^ 2 ∧
         H0 (rInf ν) (pInf ν) ν < Hhat (rInf ν) (pInf ν) ν ∧
         MFun (rInf ν) (pInf ν) ν = Hhat (rInf ν) (pInf ν) ν) ∧
       Asymptotics.IsBigO Filter.atTop (fun ν => pInf ν - (ν + 3 / 2)) (fun ν => ν⁻¹) ∧
       Asymptotics.IsBigO Filter.atTop (fun ν => rInf ν - (ν ^ 2 + ν)) (fun _ : ℝ => (1 : ℝ)) ∧
       Filter.Tendsto
         (fun ν => Hhat (rInf ν) (pInf ν) ν + ν ^ 2 + ν * Real.log (4 * Real.exp 1 * ν))
         Filter.atTop (nhds (-(3 / 2 : ℝ))))) ∧
    -- (5) Lemma 4.3 (thm_equi_curve), scaling limit, and Theorem 4.4 (small-ν equioscillation)
    (∀ p r : ℝ, IsEquiPoint p r →
      constC1 * p ^ 3 ≤ r ∧ r ≤ constC2 * p ^ 3) ∧
    (∃ rx : ℝ → ℝ,
      (∀ p ∈ Set.Ioo 0 (Real.sqrt 5), IsEquiPoint p (rx p)) ∧
      Filter.Tendsto (fun p => rx p / p ^ 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Filter.Tendsto (fun p => xPlus (rx p) p / Real.sqrt p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      (∃ p0 : ℝ → ℝ,
        (∀ᶠ ν in nhdsWithin 0 (Set.Ioi 0),
          p0 ν ∈ Set.Ioo 0 (Real.sqrt 5) ∧
          ∀ p ∈ Set.Ioo 0 (Real.sqrt 5),
            H0 (rx (p0 ν)) (p0 ν) ν ≤ H0 (rx p) p ν) ∧
        Filter.Tendsto (fun ν => p0 ν / ν ^ ((2 : ℝ) / 5))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 / 3 : ℝ) ^ ((2 : ℝ) / 5))) ∧
        Filter.Tendsto (fun ν => H0 (rx (p0 ν)) (p0 ν) ν / ν ^ ((6 : ℝ) / 5))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-constC3)))) := by
  sorry

end OMA.S_arxiv_2611_05576_c2
