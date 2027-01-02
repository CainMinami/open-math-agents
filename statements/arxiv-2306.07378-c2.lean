-- corrects: arxiv-2306.07378
import Mathlib

/-!
# Isospectral Darboux coordinates for the second element of the Painlevé 2 hierarchy

Source: https://arxiv.org/abs/2306.07378 (Olivier Marchal, Mohamad Alameddine, Isomonodromic and
isospectral deformations of meromorphic connections: the sl_2(C) case), Appendix F, (F-57) to (F-67).
Credit: @pankajarm

This is a partial answer. In the paper's worked example (one pole at infinity, `r_∞ = 5`, genus 2,
`t_{∞,4} = 1`, `t_{∞,3} = 0`, `ω = 1`) it proves that the canonical coordinates `(x₂, x₃, y₂, y₃)` of
(F-57) (symplectic form `y₂ dx₂ + y₃ dx₃`) are isospectral Darboux coordinates whose Hamiltonians are
spectral invariants. Not covered: the change of coordinates from the original coordinates to these
((F-19) to (F-57)) and the general `sl_2(C)` construction (Theorem 5.5). Functions of
`(x₂, x₃, y₂, y₃)`, the times `t₀, t₁, t₂` (for `t_{∞,0}, t_{∞,1}, t_{∞,2}`) and `λ` are polynomials
over `ℚ` in eight variables. For the Lax matrix `L(λ)`, the auxiliary matrices `A₁, A₂` and the
Hamiltonians `Ham₁, Ham₂` below, `main` proves:
(1) `-det L(λ) = λ⁶ + 2t₂λ⁴ + 2t₁λ³ + (t₂² + 2t₀)λ² + (2t₁t₂ - Ham₁)λ + (t₁² + 2t₀t₂ - 2 Ham₂)`: up to
functions of the times alone, the Hamiltonians are the two coefficients of the spectral curve
`y² = -det L(λ)` that the times do not fix (these determine the spectral invariants at infinity);
(2) the isospectral condition `∂_{t_i} L = ∂_λ A_i` (explicit time dependence), `i = 1, 2`;
(3) the isomonodromic Lax equations `∂_{t_i} L + {L, Ham_i} = ∂_λ A_i + [A_i, L]`, where
`{F, H} = Σ_j (∂F/∂x_j ∂H/∂y_j - ∂F/∂y_j ∂H/∂x_j)`.
`L`, `A₁`, `A₂`, `Ham₁` are (F-59)-(F-61), (F-64) as read from the arXiv HTML, with four apparent
slips corrected (`x₃ y₂` in `L₁₁`, the constant term `-y₂² - 2x₃y₃ - 2x₂y₂ + t₂y₂ + 2t₀` of `L₂₁`, `x₃` in
`A₁`, `x₃² y₃` in `Ham₁`); `Ham₂` is the printed Hamiltonian
(F-67) with a fifth apparent slip corrected (the printed term `-y₂³/2` is replaced by `-y₃²/2`, which
(1) and (3) need) plus `t₀ t₂ / 2`, a function of the times alone, which does not affect (3) and is
added so that (1) takes the form above. In the PDF, (F-57) is (F-18), (F-59) to (F-61) are (F-20), and
(F-64) and (F-67) are (F-21).
-/

namespace OMA.S_arxiv_2306_07378_c2

open MvPolynomial

/-- Polynomials in `λ, x₂, x₃, y₂, y₃, t₀, t₁, t₂` (variables `0, …, 7`). -/
abbrev R := MvPolynomial (Fin 8) ℚ

noncomputable def lam : R := X 0
noncomputable def x2 : R := X 1
noncomputable def x3 : R := X 2
noncomputable def y2 : R := X 3
noncomputable def y3 : R := X 4
noncomputable def t0 : R := X 5
noncomputable def t1 : R := X 6
noncomputable def t2 : R := X 7

/-- The Lax matrix `L̃(λ)` in the isospectral canonical coordinates (F-59). -/
noncomputable def L : Matrix (Fin 2) (Fin 2) R :=
  !![-lam ^ 3 + (y2 - t2) * lam + x3 * y2 + y3 - t1, lam ^ 2 + x3 * lam + x2 + C (1 / 2) * t2;
     2 * y2 * lam ^ 2 + 2 * y3 * lam - y2 ^ 2 - 2 * x3 * y3 - 2 * x2 * y2 + t2 * y2 + 2 * t0,
     lam ^ 3 - (y2 - t2) * lam - x3 * y2 - y3 + t1]

/-- The auxiliary matrix for the time `t_{∞,1}` (F-60). -/
noncomputable def A1 : Matrix (Fin 2) (Fin 2) R :=
  !![-lam + x3, 1; 2 * y2, lam - x3]

/-- The auxiliary matrix for the time `t_{∞,2}` (F-61). -/
noncomputable def A2 : Matrix (Fin 2) (Fin 2) R :=
  !![-C (1 / 2) * lam ^ 2 + C (1 / 2) * (x2 + y2) - C (1 / 4) * t2, C (1 / 2) * (lam + x3);
     y2 * lam + y3, C (1 / 2) * lam ^ 2 - C (1 / 2) * (x2 + y2) + C (1 / 4) * t2]

/-- The Hamiltonian of the `t_{∞,1}` flow (F-64). -/
noncomputable def Ham1 : R :=
  2 * x3 ^ 2 * y3 - y2 ^ 2 * x3 + 2 * x2 * x3 * y2 - 2 * y2 * y3 - 2 * x2 * y3 + t2 * x3 * y2
    + t2 * y3 + 2 * t1 * y2 - 2 * t0 * x3

/-- The Hamiltonian of the `t_{∞,2}` flow. -/
noncomputable def Ham2 : R :=
  C (1 / 2) * (t0 * t2 - 2 * t0 * x2 + 2 * t1 * x3 * y2 + 2 * t1 * y3 - C (1 / 2) * t2 ^ 2 * y2
    + t2 * x3 * y3 + C (1 / 2) * t2 * y2 ^ 2 + 2 * x2 ^ 2 * y2 + 2 * x2 * x3 * y3 + x2 * y2 ^ 2
    - x3 ^ 2 * y2 ^ 2 - 2 * x3 * y2 * y3 - y3 ^ 2)

/-- Total derivative along the Hamiltonian flow of `H` in the time variable `t`:
`∂_t F + ∂F/∂x₂ ∂H/∂y₂ + ∂F/∂x₃ ∂H/∂y₃ - ∂F/∂y₂ ∂H/∂x₂ - ∂F/∂y₃ ∂H/∂x₃`. -/
noncomputable def flow (t : Fin 8) (H F : R) : R :=
  pderiv t F + pderiv 1 F * pderiv 3 H + pderiv 2 F * pderiv 4 H
    - pderiv 3 F * pderiv 1 H - pderiv 4 F * pderiv 2 H

theorem main :
    -L.det = lam ^ 6 + 2 * t2 * lam ^ 4 + 2 * t1 * lam ^ 3 + (t2 ^ 2 + 2 * t0) * lam ^ 2
      + (2 * t1 * t2 - Ham1) * lam + (t1 ^ 2 + 2 * t0 * t2 - 2 * Ham2) ∧
    (∀ i j, pderiv 6 (L i j) = pderiv 0 (A1 i j) ∧ pderiv 7 (L i j) = pderiv 0 (A2 i j)) ∧
    (∀ i j, flow 6 Ham1 (L i j) = pderiv 0 (A1 i j) + (A1 * L - L * A1) i j) ∧
    (∀ i j, flow 7 Ham2 (L i j) = pderiv 0 (A2 i j) + (A2 * L - L * A2) i j) := by
  sorry

end OMA.S_arxiv_2306_07378_c2
