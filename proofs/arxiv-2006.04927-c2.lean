import OMAStatements.S_arxiv_2006_04927_c2
import Mathlib

namespace W05b

open OMA.S_arxiv_2006_04927_c2

lemma sum_half (M : Multiset ℚ) (h : M.map (fun l => 1 - l) = M) :
    M.sum = (M.card : ℚ) / 2 := by
  have h1 : (M.map (fun l => 1 - l)).sum = (M.card : ℚ) - M.sum := by
    rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, Multiset.map_id']
    simp
  rw [h] at h1
  linarith

lemma adm_add (M₁ M₂ : Multiset ℚ) (h₁ : Admissible M₁) (h₂ : Admissible M₂) :
    Admissible (M₁ + M₂) := by
  obtain ⟨b₁, s₁, i₁⟩ := h₁
  obtain ⟨b₂, s₂, i₂⟩ := h₂
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    rcases Multiset.mem_add.mp hl with h | h
    · exact b₁ l h
    · exact b₂ l h
  · rw [Multiset.map_add, s₁, s₂]
  · intro l
    obtain ⟨n₁, hn₁⟩ := i₁ l
    obtain ⟨n₂, hn₂⟩ := i₂ l
    refine ⟨n₁ + n₂, ?_⟩
    rw [Multiset.count_add]
    push_cast
    rw [add_mul, hn₁, hn₂]

end W05b

open OMA.S_arxiv_2006_04927_c2 W05b in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_04927_c2.main := by
  intro M₁ M₂ h₁ h₂
  have hA := adm_add M₁ M₂ h₁ h₂
  have hs := sum_half (M₁ + M₂) hA.2.1
  refine ⟨hA, hs, fun g₁ g₂ c₁ c₂ => ?_⟩
  have hc : (M₁ + M₂).card = 2 * (g₁ + g₂) := by
    rw [Multiset.card_add, c₁, c₂]
    ring
  refine ⟨hc, ?_⟩
  rw [hs, hc]
  push_cast
  ring
