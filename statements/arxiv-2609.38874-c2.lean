-- corrects: arxiv-2609.38874
import Mathlib

/-!
# Stability analysis, Hopf conditions, and q = 0 first Lyapunov coefficient of a SIRS model

Source: https://arxiv.org/abs/2609.38874 (Pei Yu, Wanyue Tang and Yanni Zeng,
A codimension-5 Hopf bifurcation yielding 5 limit cycles in a SIRS epidemic model
with nonlinear incidence rate, Section 3: equations Eqn18, Eqn20, Eqn21, and
all seven cases and two Hopf conditions of Proposition Prop3.1; Section 4:
equations Eqn26-Eqn27, transversality at p_H, and the first focus value v_1
in the proof of Proposition Prop4.2).
Parent formalization: arxiv-2609.38874 (statement PR #127627 by @ceejcake;
shorter proof PR #193829 by @dr-jun; earlier proof PR #127968 by @ceejcake).

Why corrected: The review (2026-12-13) flagged arxiv-2609.38874 because it
formalized only case (1) of Proposition Prop3.1 (0 < p <= 1) and the first and
fourth lines of Eqn21, omitting cases (2)-(7), the Hopf bifurcation parameter
conditions, and the Section 4 analysis. This corrected edition keeps the parent
definition and statement verbatim and adds the remaining algebraic and
differential content of Proposition Prop3.1 and the first-focus-value analysis
of Proposition Prop4.2. Note also that the second line of Eqn21 in the source
omits the factor X_1 multiplying (1 + B) r (p_c - p); the corrected identity
included here agrees with both the first and third lines of Eqn21 identically.

What this file states (for p > 0, q >= 0, 0 < X < 1/(s+1), B >= 0, 0 < s < r < s+1):
1. Parent verbatim: E_1 = (1, 1) is an equilibrium of field, Fréchet derivative
   J exists at E_1 with Eqn21 trace and determinant, and case (1) (p <= 1).
2. Exact Routh-Hurwitz equivalence for quadratic char poly mu^2 - T mu + D = 0:
   T < 0 and D > 0 iff every complex root has strictly negative real part.
3. Corrected Eqn21 trace identities: line 2 (with X_1 restored) and line 3
   (for q != q_c), plus the threshold equivalences
   1 + 1/r < 1/X_1 iff 1/((s+1)(r+1)) < X and
   p_c < 1/X_1 iff 1/(s+1+sr) < X.
4. All seven cases (1)-(7) of Proposition Prop3.1: Tr_1 < 0, det_1 > 0, and
   every complex root of Eqn20 has strictly negative real part.
5. Both Hopf parameter conditions of Proposition Prop3.1 at B = B_H:
   B_H > 0, Tr_1 = 0, det_1 > 0, purely imaginary nonzero conjugate roots, and
   strictly negative derivative d(Tr_1)/dB = -r q / (1 + B_H)^2 < 0.
6. Section 4 (q = 0, Eqn24-Eqn27): p_H > 0, p_H < 1/X_1 iff 1/(s+1+sr) < X
   (which implies p_H > 1), at p = p_H we have Tr_1 = 0, det_1 > 0, and
   transversality d(Tr_1/2)/dp = r/2 > 0.
7. Exact first Lyapunov coefficient at q = 0, p = p_H, 1/(s+1+sr) < X < 1/(s+1):
   under the affine transform (x, y) = (1 + u, 1 + a_1 u + a_2 v) with
   a_1 = X_1/(srX) and a_2 = -omega_c X_1/(srX) (omega_c = sqrt(det_1)),
   the transformed nonlinear part (f, g) satisfies the linear normalization at
   (0, 0), and its standard Guckenheimer-Holmes coefficient
   a_GH = ((f_uuu + g_uuv) - (1/omega_c)(f_uv f_uu - g_uv g_uu - f_uu g_uu))/16
   equals X^2 * v_1(X, s, r), where v_1 is the formula in Proposition Prop4.2.
   Consequently v_1 has exact sign opposite to 2(s+1+sr)X - r - 2; for s <= 1
   it is strictly positive on (1/(s+1+sr), 1/(s+1)); for s > 1 it vanishes
   uniquely at X* = (r+2)/(2(s+1+sr)) in (1/(s+1+sr), 1/(s+1)), is positive
   below X*, and negative above X*.

Conventions: Real powers are Real.rpow; the Jacobian is the matrix of the
Fréchet derivative on Fin 2 -> R; partial derivatives of f, g in item 7 use
iterated 1D deriv at (0, 0).

Not covered: Dynamical conclusions (LAS from Routh-Hurwitz, Hopf bifurcation
theorem, existence/stability of limit cycles), the normal-form computation of
the second focus value v_2 in Proposition Prop4.2, Sections 5-7, and the open
question in the abstract on whether five is the maximal number of limit cycles
(non-existence of an admissible codimension-six weak focus).

Credit: @ceejcake, @dr-jun, @yhay81
-/

namespace OMA.S_arxiv_2609_38874_c2

/-- The right-hand side of system (13) of the paper at `v = (x, y)`, with `K` substituted from (19). -/
noncomputable def field (p q X B s r : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![r * (1 + B) * X / (1 - (s + 1) * X) * v 0 ^ p / (1 + B * v 0 ^ q) * (1 / X - v 0 - s * v 1)
      - r * v 0,
    v 0 - v 1]

/-- Auxiliary quantities from equation (18). -/
noncomputable def X1 (X s : ℝ) : ℝ := 1 - (s + 1) * X

noncomputable def pc (X s r : ℝ) : ℝ := 1 + 1 / r + X / X1 X s

noncomputable def qc (p X s r : ℝ) : ℝ := p - pc X s r

noncomputable def q1 (p X B s : ℝ) : ℝ := (B + 1) * (p * X1 X s - 1) / (B * X1 X s)

noncomputable def BH (p q X s r : ℝ) : ℝ := qc p X s r / (q - qc p X s r)

/-- Trace formula (21), line 1. -/
noncomputable def Tr1 (p q X B s r : ℝ) : ℝ :=
  -(1 / ((1 + B) * X1 X s)) *
    (B * q * r * X1 X s + r * (1 + B) * ((1 / r + 1 - p) * X1 X s + X))

/-- Determinant formula (21), line 4. -/
noncomputable def det1 (p q X B s r : ℝ) : ℝ :=
  r / ((1 + B) * X1 X s) * (B * q * X1 X s + (B + 1) * (1 - p * X1 X s))

/-- Critical exponent `p_H` at `q = 0` from equation (26). -/
noncomputable def pH (X s r : ℝ) : ℝ :=
  (r + 1 - (s + 1 + s * r) * X) / (r * X1 X s)

/-- The nonlinear remainder `f(u, v)` of the `u`-equation after the affine transform in Sec. 4. -/
noncomputable def fTrans (X s r u v : ℝ) : ℝ :=
  let x1 := X1 X s
  let w := Real.sqrt (r * (1 - pH X s r * x1) / x1)
  let K := r * X / x1
  let a1 := x1 / (s * r * X)
  let a2 := -w * x1 / (s * r * X)
  K * (1 + u) ^ (pH X s r) * (1 / X - (1 + u) - s * (1 + a1 * u + a2 * v)) -
    r * (1 + u) - w * v

/-- The nonlinear remainder `g(u, v)` of the `v`-equation after the affine transform in Sec. 4. -/
noncomputable def gTrans (X s r u v : ℝ) : ℝ :=
  let x1 := X1 X s
  let w := Real.sqrt (r * (1 - pH X s r * x1) / x1)
  (1 / w) * fTrans X s r u v

/-- The formula for the first focus value `v_1` printed in the proof of Proposition 4.2. -/
noncomputable def v1Formula (X s r : ℝ) : ℝ :=
  let x1 := X1 X s
  (-((r * X + x1) * (1 + r - (s + 1 + s * r) * X) * (2 * (s + 1 + s * r) * X - r - 2))) /
    (16 * r * X * x1 ^ 3 * ((s + 1 + s * r) * X - 1))

/-- Full algebraic and differential stability/Hopf/focus-value statement for Sections 3-4. -/
theorem main :
    (∀ T D : ℝ,
      (T < 0 ∧ 0 < D) ↔ (∀ μ : ℂ, μ ^ 2 - (T : ℂ) * μ + (D : ℂ) = 0 → μ.re < 0)) ∧
    (∀ p q X B s r : ℝ, 0 < p → 0 ≤ q → 0 < X → X < 1 / (s + 1) → 0 ≤ B → 0 < s →
      s < r → r < s + 1 →
      field p q X B s r ![1, 1] = 0 ∧
      (∃ J : Matrix (Fin 2) (Fin 2) ℝ,
        HasFDerivAt (field p q X B s r) (LinearMap.toContinuousLinearMap (Matrix.toLin' J))
          ![1, 1] ∧
        J.trace = Tr1 p q X B s r ∧
        J.det = det1 p q X B s r ∧
        (p ≤ 1 → J.trace < 0 ∧ 0 < J.det ∧
          ∀ μ : ℂ, μ ^ 2 - (J.trace : ℂ) * μ + (J.det : ℂ) = 0 → μ.re < 0)) ∧
      Tr1 p q X B s r = -(1 / ((1 + B) * X1 X s)) *
        (B * q * r * X1 X s + (1 + B) * r * (pc X s r - p) * X1 X s) ∧
      (q ≠ qc p X s r →
        Tr1 p q X B s r = -(r / (1 + B)) * (q - qc p X s r) * (B - BH p q X s r)) ∧
      (1 + 1 / r < 1 / X1 X s ↔ 1 / ((s + 1) * (r + 1)) < X) ∧
      (pc X s r < 1 / X1 X s ↔ 1 / (s + 1 + s * r) < X) ∧
      -- Proposition 3.1, cases (1)-(7)
      ((p ≤ 1 →
          Tr1 p q X B s r < 0 ∧ 0 < det1 p q X B s r) ∧
       (1 < p → p < min (pc X s r) (1 / X1 X s) →
          Tr1 p q X B s r < 0 ∧ 0 < det1 p q X B s r) ∧
       (1 / X1 X s < p → p ≤ 1 + 1 / r → q1 p X B s < q →
          X ≤ 1 / ((s + 1) * (r + 1)) → 0 < B →
          Tr1 p q X B s r < 0 ∧ 0 < det1 p q X B s r) ∧
       (1 + 1 / r < p → p < min (pc X s r) (1 / X1 X s) →
          1 / ((s + 1) * (r + 1)) < X → 0 < B →
          Tr1 p q X B s r < 0 ∧ 0 < det1 p q X B s r) ∧
       (pc X s r < p → p ≤ 1 / X1 X s → qc p X s r < q →
          1 / (s + 1 + s * r) < X → BH p q X s r < B →
          Tr1 p q X B s r < 0 ∧ 0 < det1 p q X B s r) ∧
       (max (1 / X1 X s) (1 + 1 / r) < p → p ≤ pc X s r → q1 p X B s < q →
          X < 1 / (s + 1 + s * r) → 0 < B →
          Tr1 p q X B s r < 0 ∧ 0 < det1 p q X B s r) ∧
       (max (pc X s r) (1 / X1 X s) < p → max (qc p X s r) (q1 p X B s) < q →
          BH p q X s r < B →
          Tr1 p q X B s r < 0 ∧ 0 < det1 p q X B s r)) ∧
      -- Proposition 3.1, both Hopf conditions at B = B_H
      ((pc X s r < p → p ≤ 1 / X1 X s → qc p X s r < q → 1 / (s + 1 + s * r) < X →
          0 < BH p q X s r ∧
          Tr1 p q X (BH p q X s r) s r = 0 ∧
          0 < det1 p q X (BH p q X s r) s r ∧
          (∀ μ : ℂ, μ ^ 2 - (Tr1 p q X (BH p q X s r) s r : ℂ) * μ +
            (det1 p q X (BH p q X s r) s r : ℂ) = 0 → μ.re = 0 ∧ μ.im ≠ 0) ∧
          HasDerivAt (fun b => Tr1 p q X b s r)
            (-(r * q / (1 + BH p q X s r) ^ 2)) (BH p q X s r) ∧
          -(r * q / (1 + BH p q X s r) ^ 2) < 0) ∧
       (max (pc X s r) (1 / X1 X s) < p → qc p X s r < q →
          q1 p X (BH p q X s r) s < q →
          0 < BH p q X s r ∧
          Tr1 p q X (BH p q X s r) s r = 0 ∧
          0 < det1 p q X (BH p q X s r) s r ∧
          (∀ μ : ℂ, μ ^ 2 - (Tr1 p q X (BH p q X s r) s r : ℂ) * μ +
            (det1 p q X (BH p q X s r) s r : ℂ) = 0 → μ.re = 0 ∧ μ.im ≠ 0) ∧
          HasDerivAt (fun b => Tr1 p q X b s r)
            (-(r * q / (1 + BH p q X s r) ^ 2)) (BH p q X s r) ∧
          -(r * q / (1 + BH p q X s r) ^ 2) < 0))) ∧
    -- Section 4 (q = 0), p_H, transversality, and exact first Lyapunov coefficient
    (∀ X B s r : ℝ, 0 < X → X < 1 / (s + 1) → 0 ≤ B → 0 < s → s < r → r < s + 1 →
      0 < pH X s r ∧
      (pH X s r < 1 / X1 X s ↔ 1 / (s + 1 + s * r) < X) ∧
      (1 / (s + 1 + s * r) < X →
        1 < pH X s r ∧
        Tr1 (pH X s r) 0 X B s r = 0 ∧
        0 < det1 (pH X s r) 0 X B s r ∧
        HasDerivAt (fun p' => Tr1 p' 0 X B s r / 2) (r / 2) (pH X s r) ∧
        0 < r / 2 ∧
        let w := Real.sqrt (det1 (pH X s r) 0 X B s r)
        let f := fTrans X s r
        let g := gTrans X s r
        let f_uu := deriv (deriv (fun u => f u 0)) 0
        let f_uv := deriv (fun u => deriv (fun v => f u v) 0) 0
        let f_uuu := deriv (deriv (deriv (fun u => f u 0))) 0
        let g_uu := deriv (deriv (fun u => g u 0)) 0
        let g_uv := deriv (fun u => deriv (fun v => g u v) 0) 0
        let g_uuv := deriv (deriv (fun u => deriv (fun v => g u v) 0)) 0
        f 0 0 = 0 ∧ g 0 0 = 0 ∧
        deriv (fun u => f u 0) 0 = 0 ∧ deriv (fun v => f 0 v) 0 = 0 ∧
        deriv (fun u => g u 0) 0 = 0 ∧ deriv (fun v => g 0 v) 0 = 0 ∧
        ((f_uuu + g_uuv) - (1 / w) * (f_uv * f_uu - g_uv * g_uu - f_uu * g_uu)) / 16 =
          X ^ 2 * v1Formula X s r ∧
        (s ≤ 1 → 0 < v1Formula X s r) ∧
        (1 < s →
          let Xstar := (r + 2) / (2 * (s + 1 + s * r))
          1 / (s + 1 + s * r) < Xstar ∧ Xstar < 1 / (s + 1) ∧
          (X < Xstar → 0 < v1Formula X s r) ∧
          (X = Xstar → v1Formula X s r = 0) ∧
          (Xstar < X → v1Formula X s r < 0)))) := by
  sorry

end OMA.S_arxiv_2609_38874_c2
