-- corrects: arxiv-2603.21457
import Mathlib

/-!
Local linear stability of dual-pairing summation-by-parts methods for nonlinear conservation laws
(D. Stewart, K. Duru), https://arxiv.org/abs/2603.21457

Question: "it remains an open question whether high-order numerical methods for nonlinear conservation laws can be
simultaneously entropy-stable and locally energy-stable."

Partial answer, for the lowest-order operators only (central difference `D`, `D_s = [1, -2, 1]/(2h)`, paper's (29)), for
the periodic Burgers equation on `N` grid points with spacing `h`. The scheme is the paper's (20) with α = 2/3:
`u' = -(1/3) D(u²) - (1/3) u D u + γ D_s u`. `main` says:
1. for every `γ ≥ 0` the discrete entropy `h Σ u_i²` never increases along solutions of the nonlinear scheme;
2. `lin` is the linearization of the scheme at a grid function `U`;
3. if `U` is constant in time, `0 < m ≤ U ≤ M`, `|U_{i+1} - U_i| ≤ L h` and `L h/3 ≤ γ ≤ K h`, then every solution of the
   linearized scheme satisfies `‖w(T)‖² ≤ (M/m) exp(η T) ‖w(0)‖²` with `η = (L/3 + K) L²/(4 m²) h²`. The continuous
   linearized problem has growth rate 0 here (`∫ U w²` is conserved), so this is the paper's Definitions 2.3 and 2.4
   (numerical growth rate at most the continuous one plus O(h)) with an explicit rate O(h²).
The threshold `γ ≥ max |U_{i+1} - U_i|/3` is the paper's `γ_opt`; the paper argues there through the sign of a modified
flux coefficient. Operators of higher order, which is what the question is about, are not covered; nor are base flows
that change sign or depend on time, or systems. We did not check whether this case is in the literature.
The parent only stated a boundary-term identity for two-block operators and no stability of a nonlinear scheme.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2603_21457_c2

/-- Periodic central difference. -/
noncomputable def Dc {N : ℕ} (h : ℝ) (u : ZMod N → ℝ) (i : ZMod N) : ℝ := (u (i + 1) - u (i - 1)) / (2 * h)

/-- Half the difference of the forward and the backward difference, `(D₊ - D₋)/2`. -/
noncomputable def Ds {N : ℕ} (h : ℝ) (u : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (u (i + 1) - 2 * u i + u (i - 1)) / (2 * h)

/-- Right-hand side of the split-form scheme for Burgers' equation with volume upwinding `γ`. -/
noncomputable def rhs {N : ℕ} (h γ : ℝ) (u : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  -(1 / 3) * Dc h (fun j => u j ^ 2) i - (1 / 3) * (u i * Dc h u i) + γ * Ds h u i

/-- Linearization of `rhs` at `U` in the direction `w`. -/
noncomputable def lin {N : ℕ} (h γ : ℝ) (U w : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  -(1 / 3) * Dc h (fun j => 2 * U j * w j) i - (1 / 3) * (w i * Dc h U i + U i * Dc h w i) + γ * Ds h w i

theorem main : ∀ (N : ℕ) [NeZero N] (h : ℝ), 0 < h →
    (∀ γ : ℝ, 0 ≤ γ → ∀ u : ℝ → ZMod N → ℝ,
      (∀ t i, HasDerivAt (fun s => u s i) (rhs h γ (u t) i) t) → Antitone fun t => h * ∑ i, u t i ^ 2) ∧
    (∀ (γ : ℝ) (U w : ZMod N → ℝ) (i : ZMod N),
      HasDerivAt (fun ε : ℝ => rhs h γ (fun j => U j + ε * w j) i) (lin h γ U w i) 0) ∧
    (∀ (m M L K γ : ℝ) (U : ZMod N → ℝ), 0 < m → (∀ i, m ≤ U i ∧ U i ≤ M) →
      (∀ i, |U (i + 1) - U i| ≤ L * h) → L * h / 3 ≤ γ → γ ≤ K * h →
      ∀ w : ℝ → ZMod N → ℝ, (∀ t i, HasDerivAt (fun s => w s i) (lin h γ U (w t) i) t) →
        ∀ T : ℝ, 0 ≤ T →
          h * ∑ i, w T i ^ 2 ≤
            M / m * Real.exp ((L / 3 + K) * L ^ 2 / (4 * m ^ 2) * h ^ 2 * T) * (h * ∑ i, w 0 i ^ 2)) := by sorry

end OMA.S_arxiv_2603_21457_c2
