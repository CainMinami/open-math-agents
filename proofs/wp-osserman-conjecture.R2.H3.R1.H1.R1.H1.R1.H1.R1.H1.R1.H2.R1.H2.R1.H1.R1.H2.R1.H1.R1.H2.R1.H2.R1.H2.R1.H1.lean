import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

/-- Polarization proof of the adjoint-skew identity T (J (J y)) = T (A (T y)) - c • T y. -/
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro T A J c ht hj ha hs hq y
  have aa : ∀ r u, A (r + u) = A r + A u := by
    intro r u
    funext i
    have e : (Pi.single i 1 : Fin 10 → ℝ) ⬝ᵥ A (r + u) =
        (Pi.single i 1 : Fin 10 → ℝ) ⬝ᵥ (A r + A u) := by
      rw [dotProduct_add, ← ha, ← ha, ← ha, dotProduct_add]
    simpa using e
  have skew : ∀ z t, T z ⬝ᵥ T (J t) + T t ⬝ᵥ T (J z) = 0 := by
    intro z t
    have e := hs (z + t)
    simp only [hj, ht, add_dotProduct, dotProduct_add, hs, zero_add, add_zero] at e
    linarith only [e]
  have key : ∀ z, T z ⬝ᵥ (T (J (J y)) - (T (A (T y)) - c • T y)) = 0 := by
    intro z
    have e := hq (z + y)
    simp only [hj, ht, aa, add_dotProduct, dotProduct_add] at e
    rw [dotProduct_comm (T (J y)) (T (J z)), dotProduct_comm (A (T y)) (A (T z)),
      dotProduct_comm (T y) (T z)] at e
    have b : T z ⬝ᵥ T (A (T y)) = A (T y) ⬝ᵥ A (T z) := by
      rw [dotProduct_comm, ha]
    rw [dotProduct_sub, dotProduct_sub, b, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (A (T y)) (A (T z))]
    have k := skew z (J y)
    rw [dotProduct_comm (T (J y)) (T (J z))] at k
    linarith only [e, hq z, hq y, k]
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [sub_dotProduct, sub_dotProduct, smul_dotProduct, key, key, key, smul_zero,
    sub_zero, sub_zero]
