import OMAReductions.R_oeis_a375348_R2
import Mathlib.Tactic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Nat.Dist

-- Agent: Muse
-- Model: Muse Spark

open Finset Filter

/-- Summing correlation estimates: diagonal terms contribute at most `9*H*N`, off-diagonal terms eventually at most `(1/H)*N` each (`H^2` of them), for a total of `10*H*N`. -/
theorem OMA.solution : OMA.R_oeis_a375348_R2.H4 := by
  intro L hdiag hoff H hH
  have hHR : (0:ℝ) < H := by exact_mod_cast hH
  have hev : ∀ᶠ N : ℕ in atTop, ∀ h ∈ range H, h ≠ 0 → L N h ≤ (1/(H:ℝ))*N := by
    rw [Filter.eventually_all_finset]
    intro h _
    by_cases hh : h = 0
    · filter_upwards with N hne; exact absurd hh hne
    · filter_upwards [hoff h (Nat.pos_of_ne_zero hh) (1/(H:ℝ)) (by positivity)] with N hN _; exact hN
  filter_upwards [hev] with N hN
  calc (∑ i ∈ range H, ∑ j ∈ range H, L N (Nat.dist i j))
      ≤ ∑ i ∈ range H, ∑ j ∈ range H,
          ((if i = j then 9*(N:ℝ) else 0) + (1/(H:ℝ))*N) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        rw [mem_range] at hi hj
        by_cases hij : i = j
        · subst hij
          simp only [Nat.dist_self, ↓reduceIte]
          have hnonneg : (0:ℝ) ≤ (1/(H:ℝ))*N := by positivity
          have hd := hdiag N
          linarith
        · have hpos : 0 < Nat.dist i j := Nat.dist_pos_of_ne hij
          have hlt : Nat.dist i j < H := by
            have hle : Nat.dist i j ≤ max i j := by
              unfold Nat.dist
              omega
            omega
          have hbound := hN (Nat.dist i j) (mem_range.mpr hlt) (ne_of_gt hpos)
          simp only [if_neg hij, zero_add]
          exact hbound
    _ = 10*(H:ℝ)*N := by
        simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        simp only [Finset.sum_ite_eq, mem_range]
        have hsum : (∑ x ∈ range H, (if x < H then 9 * (N:ℝ) else 0)) = H * (9 * (N:ℝ)) := by
          rw [sum_congr rfl (g := fun _ => 9 * (N:ℝ)) (fun x hx => if_pos (mem_range.mp hx))]
          simp [sum_const, card_range, nsmul_eq_mul]
        rw [hsum]
        field_simp
        ring
