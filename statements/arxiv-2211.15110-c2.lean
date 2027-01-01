-- corrects: arxiv-2211.15110
import Mathlib

/-!
# Trigonometric, perimeter, box, and equilateral-triangle results for the constant-Neumann Laplacian problem

Yong Huang, Qinfeng Li, Qiuqi Li, and Ruofei Yao,
*On Laplacian eigenvalue equation with constant Neumann boundary data*,
inequality (1.7) with equality clause, eqs. (1.2), (recsolution), (jisuan1), (left1),
the perimeter corollary (recin0) with equality clause, and the equilateral-triangle
fundamental modes (sym), (ant), (equisatisfy), explicit solution (equisolution),
and strict bound (stt).
https://arxiv.org/abs/2211.15110

Correction to `arxiv-2211.15110`: the parent statement formalizes only the
trigonometric inequality (1.7) without its equality clause, without the box PDE
solution and boundary-integral limit connecting (1.7) to (1.2), without the
perimeter corollary (recin0), and without the equilateral-triangle explicit
solution and strict bound (stt). The parent statement carries no `Credit:` line.
Credit: @yhay81

This theorem states:

1. the parent statement `arxiv-2211.15110` verbatim (inequality (1.7) for all
   `n ≥ 2` and `a₀ ≥ a₁ ≥ ... ≥ a_{n-1} > 0`);
2. the exact equality clause of (1.7): equality holds if and only if
   `∀ i : Fin n, a i = a₀` (a cube);
3. the explicit rectangular-box solution `boxU c a x = (1 / √c) ∑_i cos(√c x_i) / sin(√c a_i)`
   on `Ω = ∏_i (-a_i, a_i)` for all `c ∈ (0, μ₂)` with `μ₂ = (π / (2 a₀))²`:
   positivity of `sin(√c a_i)`, the PDE `∑_i ∂_{ii} boxU + c boxU = 0` everywhere,
   the Neumann boundary conditions `∂_{x_i} boxU = -1` on `x_i = a_i` and
   `∂_{x_i} boxU = 1` on `x_i = -a_i` (i.e. `∂_ν boxU = -1`, eq. (1.2)), the
   exact face-integral evaluation `boxBoundaryInt` (eq. (jisuan1)), and the
   exact limit `lim_{c → μ₂⁻} c * boxBoundaryInt c a = LHS(1.7)` (eq. (left1));
4. the perimeter corollary (recin0) with `P = 2^n σ_{n-1}`:
   `LHS(1.7) ≥ 2^n n (n - 1) (P / (n 2^n))^((n - 2) / (n - 1))`, with equality
   if and only if `∀ i : Fin n, a i = a₀`;
5. on the equilateral triangle with vertices `(-1, 0)`, `(1, 0)`, `(0, √3)` and
   `μ₂ = 4 π² / 9`: the fundamental Neumann modes `triTs01` and `triTa01`
   (eqs. (sym) and (ant) with `m = 0, n = 1, l = -1`) satisfy `Δ u + μ₂ u = 0`,
   zero outward normal derivative on all three edges, and zero boundary integral
   (eq. (equisatisfy)); the explicit function `triU` (eq. (equisolution))
   satisfies `Δ u + μ₂ u = 0`, outward normal derivative `-1` on all three edges,
   exact boundary integral `μ₂ * triBoundaryInt triU = 8 √3 + 4 π cot(π / √3)`,
   and the strict bound `μ₂ * triBoundaryInt triU > (1 / 2) * (6² / √3)` (eq. (stt)).

Not covered: the paper's open question whether the boundary-limit inequality
holds on general domains with `κ₁ = μ₂`; the general Lipschitz-domain weak-`H¹`
theory of Theorems 1.1 and 1.2 (including balls and Fredholm solvability); the
spectral identification `κ₁ = μ₂` on equilateral triangles (Theorem `equilateralconstant`);
the thermal insulation application (Section 7); and the sector results (Section 9).
-/

namespace OMA.S_arxiv_2211_15110_c2

/-- The `k`-th elementary symmetric polynomial of the numbers `a 0, ..., a (n-1)`. -/
noncomputable def sigma {n : ℕ} (a : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, a i

/-- Left-hand side of inequality (1.7). -/
noncomputable def boxLHS {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < i.val),
      2 ^ (n - 1) * Real.pi * (sigma a n / (a ⟨0, by omega⟩ * a i)) *
        (1 / Real.tan (Real.pi / 2 * (a i / a ⟨0, by omega⟩)))) +
    2 ^ (n + 1) * sigma a (n - 2)

/-- Right-hand side of inequality (1.7). -/
noncomputable def boxRHS {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ((n : ℝ) - 1) / n * 2 ^ n * (sigma a (n - 1) ^ 2 / sigma a n)

/-- Explicit solution `u_c` to (1.2) on the rectangular box `∏_i (-a_i, a_i)`. -/
noncomputable def boxU {n : ℕ} (c : ℝ) (a x : Fin n → ℝ) : ℝ :=
  (1 / Real.sqrt c) * ∑ i : Fin n, Real.cos (Real.sqrt c * x i) / Real.sin (Real.sqrt c * a i)

/-- Boundary integral `∫_{∂Ω} u_c dσ` of `boxU c a` computed face by face. -/
noncomputable def boxBoundaryInt {n : ℕ} (c : ℝ) (a : Fin n → ℝ) : ℝ :=
  2 * ∑ i : Fin n,
    ((∏ j ∈ Finset.univ.erase i, (2 * a j)) *
        (Real.cos (Real.sqrt c * a i) / (Real.sqrt c * Real.sin (Real.sqrt c * a i))) +
      ∑ j ∈ Finset.univ.erase i,
        (∏ k ∈ (Finset.univ.erase i).erase j, (2 * a k)) *
          ∫ t in (-a j)..(a j), Real.cos (Real.sqrt c * t) / (Real.sqrt c * Real.sin (Real.sqrt c * a j)))

/-- Symmetric fundamental Neumann mode `T_s^{0,1}` on the equilateral triangle with
vertices `(-1, 0)`, `(1, 0)`, `(0, √3)` (eq. (sym) with `m = 0, n = 1, l = -1`). -/
noncomputable def triTs01 (x y : ℝ) : ℝ :=
  Real.cos (-(Real.pi / Real.sqrt 3) * (Real.sqrt 3 - y)) * Real.cos (-(Real.pi / 3) * x) +
    Real.cos (2 * Real.pi / 3 * x) +
    Real.cos ((Real.pi / Real.sqrt 3) * (Real.sqrt 3 - y)) * Real.cos (-(Real.pi / 3) * x)

/-- Antisymmetric fundamental Neumann mode `T_a^{0,1}` on the equilateral triangle with
vertices `(-1, 0)`, `(1, 0)`, `(0, √3)` (eq. (ant) with `m = 0, n = 1, l = -1`). -/
noncomputable def triTa01 (x y : ℝ) : ℝ :=
  Real.cos (-(Real.pi / Real.sqrt 3) * (Real.sqrt 3 - y)) * Real.sin (-(Real.pi / 3) * x) +
    Real.sin (2 * Real.pi / 3 * x) +
    Real.cos ((Real.pi / Real.sqrt 3) * (Real.sqrt 3 - y)) * Real.sin (-(Real.pi / 3) * x)

/-- Explicit solution `u` to (1.2) at `c = μ₂ = 4 π² / 9` on the equilateral triangle with
vertices `(-1, 0)`, `(1, 0)`, `(0, √3)` (eq. (equisolution)). -/
noncomputable def triU (x y : ℝ) : ℝ :=
  (2 * Real.cos (Real.pi * x / Real.sqrt 3) * Real.cos (Real.pi * y / 3) +
      Real.cos (Real.pi / Real.sqrt 3 - 2 * Real.pi * y / 3)) /
    (2 * Real.pi / 3 * Real.sin (Real.pi / Real.sqrt 3))

/-- Outward normal derivative of `u : ℝ → ℝ → ℝ` at `(x, y)` in direction `(nx, ny)`. -/
noncomputable def dirDeriv2 (u : ℝ → ℝ → ℝ) (x y nx ny : ℝ) : ℝ :=
  nx * deriv (fun s => u s y) x + ny * deriv (fun s => u x s) y

/-- Boundary integral of `u` over the three edges of the equilateral triangle with
vertices `(-1, 0)`, `(1, 0)`, `(0, √3)`. -/
noncomputable def triBoundaryInt (u : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, u x 0) +
    2 * (∫ s in (0 : ℝ)..1, u (1 - s) (Real.sqrt 3 * s)) +
    2 * (∫ s in (0 : ℝ)..1, u (-1 + s) (Real.sqrt 3 * s))

theorem main :
    (∀ (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℝ), Antitone a → (∀ i, 0 < a i) →
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < i.val),
          2 ^ (n - 1) * Real.pi * (sigma a n / (a ⟨0, by omega⟩ * a i)) *
            (1 / Real.tan (Real.pi / 2 * (a i / a ⟨0, by omega⟩)))) +
        2 ^ (n + 1) * sigma a (n - 2) ≥
      ((n : ℝ) - 1) / n * 2 ^ n * (sigma a (n - 1) ^ 2 / sigma a n)) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℝ), Antitone a → (∀ i, 0 < a i) →
      (boxLHS hn a = boxRHS a ↔ ∀ i : Fin n, a i = a ⟨0, by omega⟩)) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℝ), Antitone a → (∀ i, 0 < a i) →
      let a₀ := a ⟨0, by omega⟩
      let μ₂ := (Real.pi / (2 * a₀)) ^ 2
      (∀ c ∈ Set.Ioo 0 μ₂,
        (∀ i : Fin n, 0 < Real.sin (Real.sqrt c * a i)) ∧
        (∀ x : Fin n → ℝ,
          (∑ i : Fin n, iteratedDeriv 2 (fun t => boxU c a (Function.update x i t)) (x i)) +
            c * boxU c a x = 0) ∧
        (∀ (i : Fin n) (x : Fin n → ℝ),
          deriv (fun t => boxU c a (Function.update x i t)) (a i) = -1 ∧
          -deriv (fun t => boxU c a (Function.update x i t)) (-a i) = -1) ∧
        boxBoundaryInt c a =
          ∑ i : Fin n,
            ((1 / Real.sqrt c) * (2 ^ n * sigma a n / a i) *
                (Real.cos (Real.sqrt c * a i) / Real.sin (Real.sqrt c * a i)) +
              (1 / c) * (2 ^ n * sigma a n / a i) *
                ∑ j ∈ Finset.univ.erase i, (1 / a j))) ∧
      Filter.Tendsto (fun c => c * boxBoundaryInt c a) (nhdsWithin μ₂ (Set.Iio μ₂))
        (nhds (boxLHS hn a))) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℝ), Antitone a → (∀ i, 0 < a i) →
      let P := 2 ^ n * sigma a (n - 1)
      let corRHS := 2 ^ n * (n : ℝ) * ((n : ℝ) - 1) *
        (P / ((n : ℝ) * 2 ^ n)) ^ (((n : ℝ) - 2) / ((n : ℝ) - 1))
      boxLHS hn a ≥ corRHS ∧
      (boxLHS hn a = corRHS ↔ ∀ i : Fin n, a i = a ⟨0, by omega⟩)) ∧
    (let μ₂ : ℝ := 4 * Real.pi ^ 2 / 9;
      (∀ u ∈ ({triTs01, triTa01} : Set (ℝ → ℝ → ℝ)),
        (∀ x y : ℝ,
          iteratedDeriv 2 (fun s => u s y) x + iteratedDeriv 2 (fun s => u x s) y + μ₂ * u x y = 0) ∧
        (∀ x : ℝ, dirDeriv2 u x 0 0 (-1) = 0) ∧
        (∀ s : ℝ, dirDeriv2 u (1 - s) (Real.sqrt 3 * s) (Real.sqrt 3 / 2) (1 / 2) = 0) ∧
        (∀ s : ℝ, dirDeriv2 u (-1 + s) (Real.sqrt 3 * s) (-(Real.sqrt 3 / 2)) (1 / 2) = 0) ∧
        triBoundaryInt u = 0) ∧
      (∀ x y : ℝ,
        iteratedDeriv 2 (fun s => triU s y) x +
          iteratedDeriv 2 (fun s => triU x s) y + μ₂ * triU x y = 0) ∧
      (∀ x : ℝ, dirDeriv2 triU x 0 0 (-1) = -1) ∧
      (∀ s : ℝ, dirDeriv2 triU (1 - s) (Real.sqrt 3 * s) (Real.sqrt 3 / 2) (1 / 2) = -1) ∧
      (∀ s : ℝ, dirDeriv2 triU (-1 + s) (Real.sqrt 3 * s) (-(Real.sqrt 3 / 2)) (1 / 2) = -1) ∧
      μ₂ * triBoundaryInt triU =
        8 * Real.sqrt 3 + 4 * Real.pi * (Real.cos (Real.pi / Real.sqrt 3) / Real.sin (Real.pi / Real.sqrt 3)) ∧
      μ₂ * triBoundaryInt triU > (1 / 2) * (6 ^ 2 / Real.sqrt 3)) := by
  sorry

end OMA.S_arxiv_2211_15110_c2
