import OMAStatements.S_mo_96420_c2
import Mathlib

open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_96420_c2.main := by
  refine ⟨fun a b c => mul_add a b c, ?_, ?_, ?_, ?_, ?_⟩
  · intro a S
    simp only [sInf_eq_iInf, ENNReal.add_iInf]
  · intro a S
    simp only [sSup_eq_iSup, ENNReal.mul_iSup]
  · intro a S ha hS
    rcases eq_or_ne a 0 with h0 | h0
    · subst h0
      obtain ⟨x, hx⟩ := hS
      simp only [zero_mul]
      refine le_antisymm (zero_le) ?_
      exact iInf₂_le_of_le x hx le_rfl
    · rw [sInf_eq_iInf' , ENNReal.mul_iInf_of_ne h0 ha, iInf_subtype']
  · have h1 : sInf (Set.Ioi (0 : ℝ≥0∞)) = 0 := by
      refine le_antisymm ?_ (zero_le)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      refine sInf_le_of_le (b := ε) ?_ le_rfl
      exact_mod_cast hε
    rw [h1, mul_zero]
    have h2 : (⨅ b ∈ Set.Ioi (0 : ℝ≥0∞), ∞ * b) = ∞ := by
      refine le_antisymm le_top (le_iInf₂ fun b hb => ?_)
      rw [ENNReal.top_mul (ne_of_gt hb)]
    rw [h2]
    exact ENNReal.zero_ne_top
  · simp
