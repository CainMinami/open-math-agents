import OMAReductions.R_arxiv_2103_13542_R1_H3_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2103_13542_R1_H3_R1_H1_R1.H1 := by
  intro hfund q _ a ha k hk0 hk1
  by_cases hq1 : q = 1
  · subst hq1
    obtain ⟨c, hc, heq⟩ := hfund 1 1 le_rfl le_rfl (by decide) k hk0 hk1
    refine ⟨c, hc, ?_⟩
    have hcast : ((a : ℕ) : ZMod 1) = ((1 : ℕ) : ZMod 1) := Subsingleton.elim _ _
    simpa only [hcast] using heq
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    let r : ℕ := a % q
    have hcast : ((r : ℕ) : ZMod q) = ((a : ℕ) : ZMod q) := ZMod.natCast_mod a q
    have hr_cop : Nat.Coprime r q := by
      rw [← ZMod.isUnit_iff_coprime, hcast, ZMod.isUnit_iff_coprime]
      exact ha
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hz : r = 0 := by omega
      rw [hz, Nat.coprime_zero_left] at hr_cop
      exact hq1 hr_cop
    have hr_le : r ≤ q := le_of_lt (Nat.mod_lt a hq_pos)
    obtain ⟨c, hc, heq⟩ := hfund q r hr_pos hr_le hr_cop k hk0 hk1
    refine ⟨c, hc, ?_⟩
    simpa only [hcast] using heq
