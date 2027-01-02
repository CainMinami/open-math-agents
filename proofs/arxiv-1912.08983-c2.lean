import OMAStatements.S_arxiv_1912_08983_c2
import Mathlib

namespace Wd01D

open OMA.S_arxiv_1912_08983_c2

lemma abs_phi (q x : ℝ) (hx : x ≠ 0) : |(|x| ^ (q - 2) * x)| = |x| ^ (q - 1) := by
  have hpos : 0 < |x| := abs_pos.mpr hx
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]

lemma phi_inj (q x y : ℝ) (hq : 1 < q) (h : |x| ^ (q - 2) * x = |y| ^ (q - 2) * y) : x = y := by
  by_cases hx : x = 0
  · subst hx
    by_contra hy
    have h2 := abs_phi q y (Ne.symm hy)
    rw [← h] at h2
    simp at h2
    have : 0 < |y| ^ (q - 1) := Real.rpow_pos_of_pos (abs_pos.mpr (Ne.symm hy)) _
    linarith
  by_cases hy : y = 0
  · subst hy
    have h2 := abs_phi q x hx
    rw [h] at h2
    simp at h2
    have : 0 < |x| ^ (q - 1) := Real.rpow_pos_of_pos (abs_pos.mpr hx) _
    linarith
  have hxy : |x| = |y| := by
    have e : |x| ^ (q - 1) = |y| ^ (q - 1) := by
      rw [← abs_phi q x hx, ← abs_phi q y hy, h]
    have hq1 : 0 < q - 1 := by linarith
    rcases lt_trichotomy |x| |y| with l | l | l
    · have := Real.rpow_lt_rpow (abs_nonneg x) l hq1; linarith
    · exact l
    · have := Real.rpow_lt_rpow (abs_nonneg y) l hq1; linarith
  rw [hxy] at h
  have hc : 0 < |y| ^ (q - 2) := Real.rpow_pos_of_pos (abs_pos.mpr hy) _
  exact mul_left_cancel₀ hc.ne' h

end Wd01D

open OMA.S_arxiv_1912_08983_c2 Wd01D in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08983_c2.main := by
  intro κ q d R f v₁ v₂ hκ hq hR hc₁ hc₂ hd₁ hd₂ hs₁ hs₂ hRR
  have hder : ∀ r ∈ Set.Ioo 0 R, deriv v₁ r = deriv v₂ r := by
    intro r hr
    have e := (hs₁ r hr).trans (hs₂ r hr).symm
    have hp : 0 < r ^ (d - 1) := Real.rpow_pos_of_pos hr.1 _
    exact phi_inj q _ _ hq (mul_left_cancel₀ hp.ne' e)
  intro r hr
  obtain ⟨hr0, hrR⟩ := hr
  rcases eq_or_lt_of_le hrR with h | h
  · rw [h]; exact hRR
  set g : ℝ → ℝ := fun s => v₁ s - v₂ s with hg
  have hcont : ContinuousOn g (Set.Icc r R) := by
    apply ContinuousOn.sub
    · exact hc₁.mono (fun s hs => ⟨lt_of_lt_of_le hr0 hs.1, hs.2⟩)
    · exact hc₂.mono (fun s hs => ⟨lt_of_lt_of_le hr0 hs.1, hs.2⟩)
  have hdiff : DifferentiableOn ℝ g (Set.Ioo r R) := by
    intro s hs
    have hs' : s ∈ Set.Ioo 0 R := ⟨lt_trans hr0 hs.1, hs.2⟩
    exact ((hd₁ s hs').sub (hd₂ s hs')).differentiableWithinAt
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope g h hcont hdiff
  have hc' : c ∈ Set.Ioo 0 R := ⟨lt_trans hr0 hc.1, hc.2⟩
  have hgc : deriv g c = 0 := by
    have : deriv g c = deriv v₁ c - deriv v₂ c := deriv_sub (hd₁ c hc') (hd₂ c hc')
    rw [this, hder c hc', sub_self]
  rw [hgc] at hcd
  have hne : R - r ≠ 0 := by linarith
  have h0 : g R - g r = 0 := by
    have := hcd.symm
    rwa [div_eq_zero_iff, or_iff_left hne] at this
  simp only [hg] at h0
  linarith
