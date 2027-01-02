import OMAStatements.S_arxiv_2606_01232_c2
import Mathlib

namespace Lane2SamplingC2

open OMA.S_arxiv_2606_01232_c2 Filter Topology Finset

theorem tend_one {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun ℓ : ℝ => |x| ^ ℓ) (𝓝[>] 0) (𝓝 1) := by
  have h : ContinuousAt (fun ℓ : ℝ => |x| ^ ℓ) 0 :=
    Real.continuousAt_const_rpow (abs_ne_zero.2 hx)
  have h2 := h.tendsto
  simp only [Real.rpow_zero] at h2
  exact h2.mono_left nhdsWithin_le_nhds

theorem tend_term {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun ℓ : ℝ => |r i| ^ ℓ) (𝓝[>] 0) (𝓝 (if r i = 0 then 0 else 1)) := by
  split_ifs with h
  · have hev : (fun ℓ : ℝ => |r i| ^ ℓ) =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
      rw [h, abs_zero, Real.zero_rpow (ne_of_gt hℓ)]
    exact tendsto_const_nhds.congr' hev.symm
  · exact tend_one h

theorem card_pos' {n : ℕ} (r : Fin n → ℝ) (hr : r ≠ 0) :
    0 < (univ.filter fun i => r i ≠ 0).card := by
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hr (funext h)
  exact card_pos.2 ⟨i, by simp [hi]⟩

theorem sum_pos' {n : ℕ} (r : Fin n → ℝ) (hr : r ≠ 0) {ℓ : ℝ} :
    0 < ∑ i, |r i| ^ ℓ := by
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hr (funext h)
  have hpos : 0 < |r i| ^ ℓ := Real.rpow_pos_of_pos (abs_pos.2 hi) ℓ
  exact lt_of_lt_of_le hpos (single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg _) ℓ)
    (mem_univ i))

theorem edition_thm : ∀ (n : ℕ) (r : Fin n → ℝ), r ≠ 0 →
    (∀ ℓ : ℝ, 0 < ℓ → ∑ j, samp ℓ r j = 1) ∧
    ∀ j, Tendsto (fun ℓ => samp ℓ r j) (𝓝[>] 0)
      (𝓝 (if r j = 0 then 0 else 1 / ((Finset.univ.filter fun i => r i ≠ 0).card : ℝ))) := by
  intro n r hr
  refine ⟨fun ℓ _ => ?_, fun j => ?_⟩
  · simp only [samp]
    rw [← sum_div, div_self (sum_pos' r hr).ne']
  · have hden : Tendsto (fun ℓ : ℝ => ∑ i, |r i| ^ ℓ) (𝓝[>] 0)
        (𝓝 (∑ i, (if r i = 0 then (0 : ℝ) else 1))) :=
      tendsto_finsetSum _ fun i _ => tend_term r i
    have hsum : (∑ i, (if r i = 0 then (0 : ℝ) else 1)) =
        ((univ.filter fun i => r i ≠ 0).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine sum_congr rfl fun i _ => ?_
      by_cases h : r i = 0 <;> simp [h]
    rw [hsum] at hden
    have hc : ((univ.filter fun i => r i ≠ 0).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos' r hr).ne'
    have hlim := (tend_term r j).div hden hc
    simp only [samp]
    convert hlim using 2
    all_goals first | rfl | (split_ifs <;> simp)
end Lane2SamplingC2

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_01232_c2.main := Lane2SamplingC2.edition_thm
