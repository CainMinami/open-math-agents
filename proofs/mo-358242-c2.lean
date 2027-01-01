import OMAStatements.S_mo_358242_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358242_c2.main := by
  intro E _ _ B ι _ α ρ l m c hpos hρ hl hm hc hβ
  have hsum : ∀ x : E, B x (l - m) = ∑ i, (c i : ℝ) * B x (α i) := by
    intro x; rw [hβ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  have hL : 0 ≤ B l (l - m) := by
    rw [hsum]; exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hl i)
  have hM : 0 ≤ B m (l - m) := by
    rw [hsum]; exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hm i)
  have hR : 0 < 2 * B ρ (l - m) := by
    rw [hsum, Finset.mul_sum]
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra h; push Not at h; exact hc (funext h)
    have hterm : ∀ i, 2 * ((c i : ℝ) * B ρ (α i)) = (c i : ℝ) * B (α i) (α i) := by
      intro i; rw [← hρ i]; ring
    simp_rw [hterm]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => (c i : ℝ) * B (α i) (α i))
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hpos i).le) (Finset.mem_univ j))
    exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)) (hpos j)
  have e1 : B (l - m) (l - m) = B l (l - m) - B m (l - m) := by
    rw [LinearMap.map_sub₂]
  have e2 : B (l + ρ) (l - m) = B l (l - m) + B ρ (l - m) := by
    rw [LinearMap.map_add₂]
  rw [e1, e2]
  linarith
