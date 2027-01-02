import OMAStatements.S_mo_284972_c2
import Mathlib

open Polynomial OMA.S_mo_284972_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_284972_c2.main := by
  refine ⟨fun f => ⟨f.num, f.denom, f.monic_denom, f.num_div_denom.symm⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a s ha hs
    have hinj := IsFractionRing.injective ℂ[X] (RatFunc ℂ)
    have ha' : algebraMap ℂ[X] (RatFunc ℂ) a ≠ 0 := by
      rw [Ne, ← map_zero (algebraMap ℂ[X] (RatFunc ℂ))]; exact fun h => ha (hinj h)
    have hs' : algebraMap ℂ[X] (RatFunc ℂ) s ≠ 0 := by
      rw [Ne, ← map_zero (algebraMap ℂ[X] (RatFunc ℂ))]; exact fun h => hs.ne_zero (hinj h)
    rw [RatFunc.intDegree_div ha' hs', RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  · intro m n hmn f hf
    rcases hf with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans hmn)
  · intro n
    refine ⟨Or.inl rfl, ?_, ?_⟩
    · intro f hf g hg
      by_cases hfg : f + g = 0
      · exact Or.inl hfg
      right
      rcases hg with hg | hg
      · rw [hg, add_zero] at hfg ⊢
        rcases hf with hf | hf
        · exact absurd hf hfg
        · exact hf
      by_cases hg0 : g = 0
      · rw [hg0, add_zero] at hfg ⊢
        rcases hf with hf | hf
        · exact absurd hf hfg
        · exact hf
      have hle := RatFunc.intDegree_add_le hg0 hfg
      rcases hf with hf | hf
      · rw [hf, zero_add]; exact hg
      · exact hle.trans (max_le hf hg)
    · intro f hf
      rcases hf with hf | hf
      · left; rw [hf, neg_zero]
      · right; rw [RatFunc.intDegree_neg]; exact hf
  · intro m n f hf g hg
    rcases hf with hf | hf
    · left; rw [hf, zero_mul]
    rcases hg with hg | hg
    · left; rw [hg, mul_zero]
    by_cases hf0 : f = 0
    · left; rw [hf0, zero_mul]
    by_cases hg0 : g = 0
    · left; rw [hg0, mul_zero]
    right
    rw [RatFunc.intDegree_mul hf0 hg0]
    exact add_le_add hf hg
  · intro f
    exact ⟨f.intDegree, Or.inr le_rfl⟩
  · intro f hf
    rcases hf (f.intDegree - 1) with h | h
    · exact h
    · omega
