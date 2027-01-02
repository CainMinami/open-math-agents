import OMAStatements.S_fermionic_k_body_purity_slater_maximal

-- Reduction fermionic-k-body-purity-slater-maximal.R2
-- Credit: @TheBeems
-- Starting point: the determinant support expansion in the desk note by AI-Simulations.
-- Keep its shuffle signs instead of bounding every rectangle by its modulus.

namespace OMA.R_fermionic_k_body_purity_slater_maximal_R2

open scoped BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal

/- Group ordered determinant pairs by intersection C and symmetric difference T.
X and its complement in T specify one pair. The sign in y sorts these two blocks.
Exchanging t indices contributes another sign (-1)^t. The t=0 deficit vanishes.
For t=1 the inclusion matrix on (r-1)-subsets has Gram matrix r I + A₁,
where A₁ is single-exchange adjacency. Thus the entire first deficit is a square.
The remaining multiplicity counts the common indices in the first k positions. -/
def H1 : Prop :=
  ∀ (d k R : ℕ), 1 ≤ k → 1 ≤ R →
    let N := k + R
    let Q := fun c : Finset (Fin d) → ℂ =>
      ∑ b ∈ Finset.range N,
        let r := b + 1
        ∑ C ∈ (Finset.univ : Finset (Fin d)).powersetCard (N - r),
          ∑ T ∈ (Finset.univ \ C).powersetCard (2 * r),
            let F := T.powersetCard r
            let y := fun X : Finset (Fin d) =>
              let inv := ∑ i ∈ X, ((T \ X).filter (fun j => j < i)).card
              (-1 : ℂ) ^ inv * c (C ∪ X) * c (C ∪ (T \ X))
            let w := fun t : ℕ =>
              if t ≤ k then ((N - r).choose (k - t) : ℝ) else 0
            let inc := ∑ U ∈ T.powersetCard (r - 1),
              ‖∑ X ∈ F.filter (fun X => U ⊆ X), y X‖ ^ 2
            let mass := ∑ X ∈ F, ‖y X‖ ^ 2
            w 1 * inc +
              ∑ t ∈ (Finset.range (r + 1)).filter (fun t => 2 ≤ t),
                w t * (((r.choose t : ℝ) * mass) -
                  (-1 : ℝ) ^ t * (∑ X ∈ F,
                    ∑ Y ∈ F.filter (fun Y => (X \ Y).card = t),
                      (y X * star (y Y)).re))
    ∀ Ψ : (Fin (k + R) → Fin d) → ℂ, Antisymmetric Ψ → ∑ f, ‖Ψ f‖ ^ 2 = 1 →
      ∃ c : Finset (Fin d) → ℂ,
        (∀ A, ‖c A‖ ^ 2 =
          ∑ f : Fin (k + R) → Fin d,
            if Finset.univ.image f = A then ‖Ψ f‖ ^ 2 else 0) ∧
        Q c = (N.choose k : ℝ) * (1 - (N.choose k : ℝ) * purity Ψ)

/- A homogeneous quartic inequality on the Boolean lattice. The coefficients
must be shared across all fibers. Positivity of every separate fiber is
unnecessary and would discard the constraints between complementary products. -/
def H2 : Prop :=
  ∀ (d k R : ℕ), 1 ≤ k → 1 ≤ R →
    let N := k + R
    let Q := fun c : Finset (Fin d) → ℂ =>
      ∑ b ∈ Finset.range N,
        let r := b + 1
        ∑ C ∈ (Finset.univ : Finset (Fin d)).powersetCard (N - r),
          ∑ T ∈ (Finset.univ \ C).powersetCard (2 * r),
            let F := T.powersetCard r
            let y := fun X : Finset (Fin d) =>
              let inv := ∑ i ∈ X, ((T \ X).filter (fun j => j < i)).card
              (-1 : ℂ) ^ inv * c (C ∪ X) * c (C ∪ (T \ X))
            let w := fun t : ℕ =>
              if t ≤ k then ((N - r).choose (k - t) : ℝ) else 0
            let inc := ∑ U ∈ T.powersetCard (r - 1),
              ‖∑ X ∈ F.filter (fun X => U ⊆ X), y X‖ ^ 2
            let mass := ∑ X ∈ F, ‖y X‖ ^ 2
            w 1 * inc +
              ∑ t ∈ (Finset.range (r + 1)).filter (fun t => 2 ≤ t),
                w t * (((r.choose t : ℝ) * mass) -
                  (-1 : ℝ) ^ t * (∑ X ∈ F,
                    ∑ Y ∈ F.filter (fun Y => (X \ Y).card = t),
                      (y X * star (y Y)).re))
    ∀ c : Finset (Fin d) → ℂ, 0 ≤ Q c

theorem main : H1 → H2 → type_of% @OMA.S_fermionic_k_body_purity_slater_maximal.main := by
  intro h₁ h₂ d k R hk hR Ψ ha hn
  obtain ⟨c, _, hc⟩ := h₁ d k R hk hR Ψ ha hn
  have hp : 0 < ((k + R).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right k R)
  have h := h₂ d k R hk hR c
  rw [hc] at h
  have h' := nonneg_of_mul_nonneg_right h hp
  apply (le_div_iff₀ hp).2
  rw [mul_comm]
  exact sub_nonneg.mp h'

end OMA.R_fermionic_k_body_purity_slater_maximal_R2
