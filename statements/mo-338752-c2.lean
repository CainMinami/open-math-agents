-- corrects: mo-338752
import Mathlib

/-!
«Euclidean» local systems, https://mathoverflow.net/questions/338752
Credit: @pankajarm
Partial answer: the representation variety (before conjugation) of a genus `g` surface group in the
orientation-preserving Euclidean group `E⁺ = {z ↦ a z + t : |a| = 1}`. Fix rotation parts `a i, b i`
and translation parts `t i, u i` for the generators. Then `∏ [A_i, B_i] = id` holds iff the translations
lie in the kernel of the `ℂ`-linear form `Φ(t, u) = ∑ ((a i - 1) u i - (b i - 1) t i)`. That kernel has complex
dimension `2g - 1` unless every rotation is trivial, and is everything if they all are. The quotient by
conjugation, orientation-reversing isometries, and the symplectic, contact and Legendrian structures are not covered.
-/

namespace OMA.S_mo_338752_c2

/-- The isometry `z ↦ a z + t`. -/
def aff (a t : ℂ) : ℂ → ℂ := fun z => a * z + t

/-- The inverse of `aff a t` (for `a ≠ 0`). -/
noncomputable def affInv (a t : ℂ) : ℂ → ℂ := aff a⁻¹ (-(a⁻¹ * t))

/-- The commutator `A B A⁻¹ B⁻¹` of `A = aff a t` and `B = aff b u`. -/
noncomputable def commMap (a t b u : ℂ) : ℂ → ℂ := aff a t ∘ aff b u ∘ affInv a t ∘ affInv b u

/-- The surface relator `[A_0, B_0] ∘ ⋯ ∘ [A_{g-1}, B_{g-1}]`. -/
noncomputable def relator (g : ℕ) (a t b u : Fin g → ℂ) : ℂ → ℂ :=
  (List.finRange g).foldr (fun i f => commMap (a i) (t i) (b i) (u i) ∘ f) id

/-- The linear form `Φ(t, u) = ∑ ((a i - 1) u i - (b i - 1) t i)`. -/
noncomputable def Φ {g : ℕ} (a b : Fin g → ℂ) : ((Fin g → ℂ) × (Fin g → ℂ)) →ₗ[ℂ] ℂ :=
  ∑ i, ((a i - 1) • (LinearMap.proj i ∘ₗ LinearMap.snd ℂ (Fin g → ℂ) (Fin g → ℂ)) -
    (b i - 1) • (LinearMap.proj i ∘ₗ LinearMap.fst ℂ (Fin g → ℂ) (Fin g → ℂ)))

theorem main : ∀ (g : ℕ) (a b : Fin g → ℂ), (∀ i, ‖a i‖ = 1) → (∀ i, ‖b i‖ = 1) →
    (∀ t u : Fin g → ℂ, relator g a t b u = id ↔ (t, u) ∈ LinearMap.ker (Φ a b)) ∧
    ((∃ i, a i ≠ 1 ∨ b i ≠ 1) → Module.finrank ℂ (LinearMap.ker (Φ a b)) = 2 * g - 1) ∧
    ((∀ i, a i = 1 ∧ b i = 1) → LinearMap.ker (Φ a b) = ⊤) := by
  sorry

end OMA.S_mo_338752_c2
