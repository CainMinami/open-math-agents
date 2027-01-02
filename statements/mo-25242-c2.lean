-- corrects: mo-25242
import Mathlib

/-!
Multiplicity of zero (higher dimensional analog), https://mathoverflow.net/questions/25242
Credit: @pankajarm
This is a partial answer for the model system `(z, w) ↦ (z, 0)` on `ℂ²` (zero set the smooth curve `z = 0`), with
the smallness of the perturbation that the parent statement omitted (pointed out by reviewer mradon1337, who used
Rouché). Here a perturbation `H` is small when `z ↦ H₁(z, w)` is `c`-Lipschitz with `c < 1` on the bidisc of radius
`r`. `main` proves: every `w` has at most one zero `(z, w)` of the perturbed system in the bidisc, so a zero set that
is a union of `m` disjoint slices `z = aᵢ` has `m ≤ 1`, and the bound is attained by the unperturbed system. So
`n₁ = 1` for this system and this class of perturbations. General systems, other strata, and a general definition of `n_k` are not covered.
-/

namespace OMA.S_mo_25242_c2

/-- Zeros of `F` in the open bidisc of radius `r`. -/
def zeros (F : ℂ × ℂ → ℂ × ℂ) (r : ℝ) : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ < r ∧ ‖p.2‖ < r ∧ F p = 0}

/-- The slice `z = a` of the bidisc. -/
def slice (r : ℝ) (a : ℂ) : Set (ℂ × ℂ) :=
  {p | p.1 = a ∧ ‖p.2‖ < r}

theorem main : ∀ r : ℝ, 0 < r → ∀ c : ℝ, c < 1 → ∀ H : ℂ × ℂ → ℂ × ℂ,
    (∀ z z' w : ℂ, ‖z‖ < r → ‖z'‖ < r → ‖w‖ < r → ‖(H (z, w)).1 - (H (z', w)).1‖ ≤ c * ‖z - z'‖) →
    (∀ p q : ℂ × ℂ, p ∈ zeros (fun p => (p.1, 0) + H p) r → q ∈ zeros (fun p => (p.1, 0) + H p) r →
      p.2 = q.2 → p = q) ∧
    (∀ (m : ℕ) (a : Fin m ↪ ℂ), (∀ i, ‖a i‖ < r) →
      zeros (fun p => (p.1, 0) + H p) r = ⋃ i, slice r (a i) → m ≤ 1) ∧
    zeros (fun p => (p.1, 0)) r = slice r 0 := by
  sorry

end OMA.S_mo_25242_c2
