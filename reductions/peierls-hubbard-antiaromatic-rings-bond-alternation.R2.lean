import OMAStatements.S_peierls_hubbard_antiaromatic_rings_bond_alternation
import Mathlib

-- Reduction peierls-hubbard-antiaromatic-rings-bond-alternation.R2
-- Credit: @TheBeems
-- Inspired by the moment comparison of Harry-Jing (desk note 3095740).

namespace OMA.R_peierls_hubbard_antiaromatic_rings_bond_alternation_R2

open scoped BigOperators
open OMA.S_peierls_hubbard_antiaromatic_rings_bond_alternation

lemma expandEnergy {L : ℕ} (U k a : ℝ) (s : Fin L → ℝ) :
    energy U k a s = lowestEigenvalue (hubbard s U) +
      k * (∑ j, (s j)^2) - 2*k*a * (∑ j, s j) + k * (L * a^2) := by
  have he : (∑ j, (s j - a)^2) =
      (∑ j, (s j)^2) - 2*a * (∑ j, s j) + L * a^2 := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    have hc : (L : ℝ) * a^2 = ∑ _j : Fin L, a^2 := by simp
    rw [hc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  unfold energy
  rw [he]
  ring

/- Attainment only on the closed alternating cone, by continuity and coercivity.
No comparison with a general hopping field is part of this step. -/
def H1 : Prop :=
  ∀ L : ℕ, 4 ≤ L → L % 4 = 0 → ∀ U k a : ℝ, 0 < U → 0 < k → 0 < a →
    ∃ t : Fin L → ℝ, (∀ j, 0 ≤ t j) ∧ (∀ j, t (next (next j)) = t j) ∧
      ∀ v : Fin L → ℝ, (∀ j, 0 ≤ v j) → (∀ j, v (next (next j)) = v j) →
        energy U k a t ≤ energy U k a v

/- Approximate convex domination in three coordinates at fixed interaction.
Allow a distribution of alternating fields, without imposing a prescribed
dimerization map or requiring any one field to dominate in all coordinates.
The elastic parameters are absent. -/
def H2 : Prop :=
  ∀ L : ℕ, 4 ≤ L → L % 4 = 0 → ∀ U : ℝ, 0 < U →
    ∀ s : Fin L → ℝ, (∀ j, 0 ≤ s j) → ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (w : Fin n → ℝ) (v : Fin n → Fin L → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        (∀ i j, 0 ≤ v i j) ∧ (∀ i j, v i (next (next j)) = v i j) ∧
        (∑ i, w i * lowestEigenvalue (hubbard (v i) U)) ≤
          lowestEigenvalue (hubbard s U) + ε ∧
        (∑ i, w i * ∑ j, (v i j)^2) ≤ (∑ j, (s j)^2) + ε ∧
        (∑ j, s j) - ε ≤ ∑ i, w i * ∑ j, v i j

theorem main : H1 → H2 → type_of% @OMA.S_peierls_hubbard_antiaromatic_rings_bond_alternation.main := by
  intro h₁ h₂ L hL h4 U k a hU hk ha
  obtain ⟨t, ht, hp, hm⟩ := h₁ L hL h4 U k a hU hk ha
  refine ⟨t, ht, hp, ?_⟩
  intro s hs
  by_contra! h
  let ε := (energy U k a t - energy U k a s) / (1 + k + 2*k*a) / 2
  have hd : 0 < 1 + k + 2*k*a := by positivity
  have he : 0 < ε := half_pos (div_pos (sub_pos.mpr h) hd)
  obtain ⟨n, w, v, hw, hsum, hv, hper, hE, hQ, hS⟩ := h₂ L hL h4 U hU s hs ε he
  have hb : energy U k a t ≤
      (∑ i, w i * lowestEigenvalue (hubbard (v i) U)) +
      k * (∑ i, w i * ∑ j, (v i j)^2) -
      2*k*a * (∑ i, w i * ∑ j, v i j) + k * (L * a^2) := by
    calc
      _ = ∑ i, w i * energy U k a t := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ i, w i * energy U k a (v i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (hm (v i) (hv i) (hper i)) (hw i)
      _ = _ := by
        have hc : k * (L * a^2) = ∑ i, w i * (k * (L * a^2)) := by
          rw [← Finset.sum_mul, hsum, one_mul]
        rw [hc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [expandEnergy]
        ring
  have hq := mul_le_mul_of_nonneg_left hQ hk.le
  have hmom := mul_le_mul_of_nonneg_left hS (show 0 ≤ 2*k*a by positivity)
  have hid : ε * (1 + k + 2*k*a) = (energy U k a t - energy U k a s) / 2 := by
    dsimp [ε]
    field_simp
  linarith only [hb, hq, hmom, hE, hid, h, expandEnergy U k a s]

end OMA.R_peierls_hubbard_antiaromatic_rings_bond_alternation_R2
