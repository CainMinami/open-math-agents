import OMAStatements.S_mo_358242_c2
import Mathlib

-- Problem: mo-358242-c2: bilinear form inequality
-- Upstream: statements/mo-358242-c2.lean (declaration OMA.S_mo_358242_c2.main)
-- Credit: @taka12167
theorem OMA.solution : type_of% @OMA.S_mo_358242_c2.main := by
  intro E _ _ B ι _ α ρ l m c hα hρ hl hm hc hd
  have lin : ∀ x, B x (l - m) = ∑ i, (c i : ℝ) * B x (α i) := by
    intro x
    rw [hd, map_sum]
    simp [map_smul, smul_eq_mul]
  have e1 : B (l - m) (l - m) = B l (l - m) - B m (l - m) := by
    exact LinearMap.map_sub₂ B l m (l - m)
  have e2 : B (l + ρ) (l - m) = B l (l - m) + B ρ (l - m) := by
    exact LinearMap.map_add₂ B l ρ (l - m)
  have h1 : 0 ≤ B l (l - m) := by
    rw [lin]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hl i)
  have h2 : 0 ≤ B m (l - m) := by
    rw [lin]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hm i)
  have h3 : 0 < 2 * B ρ (l - m) := by
    rw [lin, Finset.mul_sum]
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h
      exact hc (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
    apply Finset.sum_pos'
    · intro j _
      rw [mul_left_comm, hρ j]
      exact mul_nonneg (Nat.cast_nonneg _) (hα j).le
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [mul_left_comm, hρ i]
      exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) (hα i)
  rw [e1, e2]
  linarith
