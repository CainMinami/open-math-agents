import OMAStatements.S_mo_137664_c2
import Mathlib

namespace X5_137664
open OMA.S_mo_137664_c2 Filter Topology

lemma conv (q : ℂ) (hq : ‖q‖ < 1) : Summable fun n : ℕ => ‖q ^ Nat.fib n‖ := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  rw [norm_pow]
  have := Nat.le_fib_add_one (n + 1)
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)

lemma div (q : ℂ) (hq : 1 ≤ ‖q‖) : ¬ Summable fun n : ℕ => q ^ Nat.fib n := by
  intro h
  have ht := h.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  have hle : ∀ n : ℕ, 1 ≤ ‖q ^ Nat.fib n‖ := fun n => by
    rw [norm_pow]; exact one_le_pow₀ hq
  have := ge_of_tendsto ht (Eventually.of_forall hle)
  linarith

lemma two (q : ℂ) (h0 : q ≠ 0) :
    ¬ (Summable (fun n : ℕ => q ^ Nat.fib n) ∧ Summable (fun n : ℕ => q ^ negFib n)) := by
  rintro ⟨h1, h2⟩
  rcases le_or_gt 1 ‖q‖ with hq | hq
  · exact div q hq h1
  · have ht := (h2.tendsto_atTop_zero.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))).norm
    rw [norm_zero] at ht
    have hpos : 0 < ‖q‖ := norm_pos_iff.2 h0
    have hle : ∀ k : ℕ, 1 ≤ ‖q ^ negFib (2 * id k)‖ := fun k => by
      have e : negFib (2 * id k) = -(Nat.fib (2 * k) : ℤ) := by
        simp only [negFib, id]
        rw [pow_succ, pow_mul]; simp
      rw [e, norm_zpow, zpow_neg, zpow_natCast]
      exact one_le_inv₀ (pow_pos hpos _) |>.2 (pow_le_one₀ hpos.le hq.le)
    have := ge_of_tendsto ht (Eventually.of_forall hle)
    linarith

end X5_137664

theorem OMA.solution : type_of% @OMA.S_mo_137664_c2.main :=
  fun q => ⟨X5_137664.conv q, X5_137664.div q, X5_137664.two q⟩
