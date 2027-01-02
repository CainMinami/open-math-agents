import OMAReductions.R_mo_481060_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Two-step reduction of mo-481060.R2.H2

We split `OMA.R_mo_481060_R2.H2` (existence of the limiting central-cell law `q`
with mean `π^2 / 2`) into two independent pieces:

- `H1`: existence of the limiting law `q` with `HasSum q 1`, `Summable (j * q j)`,
  and convergence of the finite-`n` expected inner central side count to `∑' j, j * q j`.
  This step is clearly easier than `mo-481060.R2.H2` because all Crofton geometry,
  chord-foot parametrization, vertex-side duality, and the exact evaluation of the
  limiting `π^2 / 2` integral are completely discharged in `H2`.
- `H2`: convergence of the finite-`n` expected inner central side count to `π^2 / 2`
  (proved in this run in `proofs/mo-481060.R2.H2.R1.H2.lean`).
-/

namespace OMA.R_mo_481060_R2_H2_R1
open OMA.S_mo_481060 MeasureTheory Set Filter
open scoped ENNReal Topology Classical

noncomputable section

/-- Step 1: Existence of the limiting central-cell law and convergence of the mean. -/
def H1 : Prop :=
  ∃ q : ℕ → ℝ,
    (∀ j : ℕ, Tendsto (fun n : ℕ =>
        (configLaw n {c | ∃ F : Face c, (0 : ℂ) ∈ F.val ∧ IsKGon c j F}).toReal)
        atTop (𝓝 (q j))) ∧
    HasSum q 1 ∧
    Summable (fun j : ℕ => (j : ℝ) * q j) ∧
    Tendsto (fun n : ℕ =>
        (∫⁻ c, (∑' (F : Face c), if (0 : ℂ) ∈ F.val ∧ IsInner F then (sideCount c F : ℝ≥0∞) else 0)
          ∂configLaw n).toReal)
      atTop (𝓝 (∑' j : ℕ, (j : ℝ) * q j))

/-- Step 2: The finite-n expected inner central side count converges to π² / 2. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
      (∫⁻ c, (∑' (F : Face c), if (0 : ℂ) ∈ F.val ∧ IsInner F then (sideCount c F : ℝ≥0∞) else 0)
        ∂configLaw n).toReal)
    atTop (𝓝 (Real.pi ^ 2 / 2))

theorem main : H1 → H2 → OMA.R_mo_481060_R2.H2 := by
  rintro ⟨q, hq, hsum1, hsumm, hlim1⟩ hlim2
  refine ⟨q, hq, hsum1, ?_⟩
  have heq : (∑' j : ℕ, (j : ℝ) * q j) = Real.pi ^ 2 / 2 :=
    tendsto_nhds_unique hlim1 hlim2
  rw [← heq]
  exact hsumm.hasSum

end
end OMA.R_mo_481060_R2_H2_R1
