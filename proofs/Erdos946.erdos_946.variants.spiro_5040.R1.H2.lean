import OMAReductions.R_Erdos946_erdos_946_variants_spiro_5040_R1
import Mathlib

open Finset
theorem OMA.solution : OMA.R_Erdos946_erdos_946_variants_spiro_5040_R1.H2 := by
  intro B X hB S hS
  have hsub : S ⊆ (Ioc B X).biUnion (fun d => (Ioc 0 X).filter (d ^ 2 ∣ ·)) := fun v hv => by
    obtain ⟨hv0, hvX, d, hd, hdv⟩ := hS v hv
    have := Nat.le_of_dvd hv0 hdv
    have := Nat.le_self_pow two_ne_zero d
    exact mem_biUnion.2 ⟨d, mem_Ioc.2 ⟨hd, by omega⟩, mem_filter.2 ⟨mem_Ioc.2 ⟨hv0, hvX⟩, hdv⟩⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  simp only [Nat.Ioc_filter_dvd_card_eq_div] at hcard
  rcases lt_or_ge X B with h | h
  · rw [Ioc_eq_empty (by omega), sum_empty, Nat.le_zero] at hcard
    simp [hcard]
  have : (S.card : ℝ) ≤ X * (B : ℝ)⁻¹ := calc
    (S.card : ℝ) ≤ ∑ d ∈ Ioc B X, ((X / d ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ d ∈ Ioc B X, X * ((d : ℝ) ^ 2)⁻¹ :=
      sum_le_sum fun d _ => by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := X) (n := d ^ 2)
    _ ≤ X * (B : ℝ)⁻¹ := by
      rw [← mul_sum]
      gcongr
      exact (sum_Ioc_inv_sq_le_sub hB.ne' h).trans (sub_le_self _ (by positivity))
  rw [← div_eq_mul_inv, le_div_iff₀' (by exact_mod_cast hB)] at this
  exact_mod_cast this
