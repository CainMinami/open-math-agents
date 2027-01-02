import OMAStatements.S_mo_226341_c2
import Mathlib

namespace W0_226341

lemma key (p : ℕ → ℕ) (r n : ℕ) : ∀ m a : ℕ, 1 ≤ m → ∑ t ∈ Finset.Ico a n, p t ≤ r * m →
    ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ S.card ≤ m - 1 ∧
      ∀ i j : ℕ, a ≤ i → j ≤ n → (∀ t ∈ Finset.Ico i j, t ∉ S) → ∑ t ∈ Finset.Ico i j, p t ≤ r := by
  intro m
  induction m with
  | zero => intro a h; omega
  | succ m ih =>
    intro a _ htot
    by_cases hsmall : ∑ t ∈ Finset.Ico a n, p t ≤ r
    · refine ⟨∅, Finset.empty_subset _, by simp, fun i j hi hj _ => ?_⟩
      refine le_trans (Finset.sum_le_sum_of_subset (fun t ht => ?_)) hsmall
      simp only [Finset.mem_Ico] at ht ⊢
      omega
    push Not at hsmall
    have han : a < n := by
      by_contra h
      rw [Finset.Ico_eq_empty (by omega)] at hsmall
      simp at hsmall
    have hex : ∃ j, r < ∑ t ∈ Finset.Ico a (j + 1), p t := ⟨n - 1, by rwa [Nat.sub_add_cancel (by omega)]⟩
    classical
    let j := Nat.find hex
    have hj : r < ∑ t ∈ Finset.Ico a (j + 1), p t := Nat.find_spec hex
    have hjmin : ∀ k < j, ¬ r < ∑ t ∈ Finset.Ico a (k + 1), p t := fun k hk => Nat.find_min hex hk
    have hjn : j < n := by
      have := Nat.find_min' hex (show r < ∑ t ∈ Finset.Ico a (n - 1 + 1), p t by
        rwa [Nat.sub_add_cancel (by omega)])
      omega
    have haj : a ≤ j := by
      by_contra h
      rw [Finset.Ico_eq_empty (by omega)] at hj
      simp at hj
    have hsplit := Finset.sum_Ico_consecutive p (show a ≤ j + 1 by omega) (show j + 1 ≤ n by omega)
    have hm : 1 ≤ m := by
      by_contra h
      have : m = 0 := by omega
      subst this
      omega
    have hrest : ∑ t ∈ Finset.Ico (j + 1) n, p t ≤ r * m := by
      rw [Nat.mul_succ] at htot
      omega
    obtain ⟨S', hS'n, hS'c, hS'⟩ := ih (j + 1) hm hrest
    refine ⟨insert j S', ?_, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Finset.mem_range.mpr hjn
      · exact hS'n ht
    · calc (insert j S').card ≤ S'.card + 1 := Finset.card_insert_le _ _
        _ ≤ m + 1 - 1 := by omega
    · intro i k hi hk hfree
      by_cases hik : k ≤ i
      · rw [Finset.Ico_eq_empty (by omega)]; simp
      by_cases hkj : k ≤ j
      · -- the interval lies left of the cut
        have h1 : ∑ t ∈ Finset.Ico i k, p t ≤ ∑ t ∈ Finset.Ico a (k - 1 + 1), p t := by
          apply Finset.sum_le_sum_of_subset
          intro t ht
          simp only [Finset.mem_Ico] at ht ⊢
          omega
        have h2 := hjmin (k - 1) (by omega)
        omega
      by_cases hij : j < i
      · exact hS' i k (by omega) hk (fun t ht hts => hfree t ht (Finset.mem_insert_of_mem hts))
      · exact absurd (Finset.mem_insert_self j S')
          (hfree j (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))

end W0_226341

open W0_226341 in
theorem OMA.solution : type_of% @OMA.S_mo_226341_c2.main := by
  intro n r m p hm htot
  obtain ⟨S, hSn, hSc, hS⟩ := key p r n m 0 hm (by rwa [Finset.range_eq_Ico] at htot)
  exact ⟨S, hSn, hSc, fun i j hj hfree => hS i j (Nat.zero_le _) hj hfree⟩
