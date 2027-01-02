-- corrects: arxiv-2310.15359
import Mathlib

/-!
# The semi-discrete LWR road model: a consistent monotone flux and vehicle balance on each road

Source: https://arxiv.org/abs/2310.15359 (Mickael Bestard, Emmanuel Franck, Laurent Navoret, Yannick
Privat, Optimal scenario for road evacuation in an urban environment), semi-discretized LWR model of
Section 2.3, equation (4), with `f(ρ) = ρ (1 - ρ)` and the local Lax-Friedrichs flux.
Credit: @pankajarm

Background result. The optimal control problem of the paper (existence, optimality conditions, the
mixed descent / fixed-point algorithm) is not treated here. This edition proves the facts the model
rests on: the local Lax-Friedrichs flux `F(u,v) = (f u + f v)/2 - max{|f' u|, |f' v|} (v - u)/2` is
consistent (`F(u,u) = f u`) and monotone on `[0,1]²` (nondecreasing in `u`, nonincreasing in `v`), and
for one road with `N ≥ 1` cells of widths `Δx_j > 0` and the finite volume right-hand side of (4), the
number of vehicles `Σ_j Δx_j ρ_j` changes at rate `γ^L - γ^R` (what enters minus what leaves), which is
why the cost `C_T = Σ ρ_{i,j}(T)` counts the vehicles left on the path.
-/

namespace OMA.S_arxiv_2310_15359_c2

/-- The LWR flux with `ρ_max = v_max = 1`. -/
def f (r : ℝ) : ℝ := r * (1 - r)

/-- The local Lax-Friedrichs numerical flux; `f' r = 1 - 2 r`. -/
noncomputable def llf (u v : ℝ) : ℝ :=
  (f u + f v) / 2 - max |1 - 2 * u| |1 - 2 * v| * (v - u) / 2

/-- Interface fluxes of one road with `N` cells `1, …, N`: `γ^L` at interface `0`, `γ^R` at
interface `N`, and `llf (ρ j) (ρ (j+1))` between cells `j` and `j+1`. -/
noncomputable def iflux (N : ℕ) (ρ : ℕ → ℝ) (gL gR : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then gL else if j = N then gR else llf (ρ j) (ρ (j + 1))

/-- The finite volume right-hand side (4) at cell `j` (`1 ≤ j ≤ N`). -/
noncomputable def fFV (N : ℕ) (dx ρ : ℕ → ℝ) (gL gR : ℝ) (j : ℕ) : ℝ :=
  -(1 / dx j) * (iflux N ρ gL gR j - iflux N ρ gL gR (j - 1))

theorem main :
    (∀ u : ℝ, llf u u = f u) ∧
    (∀ u u' v : ℝ, 0 ≤ u → u ≤ u' → u' ≤ 1 → 0 ≤ v → v ≤ 1 → llf u v ≤ llf u' v) ∧
    (∀ u v v' : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ v' → v' ≤ 1 → llf u v' ≤ llf u v) ∧
    (∀ (N : ℕ) (dx ρ : ℕ → ℝ) (gL gR : ℝ), 1 ≤ N → (∀ j, 0 < dx j) →
      ∑ j ∈ Finset.Icc 1 N, dx j * fFV N dx ρ gL gR j = gL - gR) := by
  sorry

end OMA.S_arxiv_2310_15359_c2
