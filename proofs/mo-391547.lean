import OMAStatements.S_mo_391547
import Mathlib

open OMA.S_mo_391547

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_391547.main := by
  intro n hn k
  have hPgen : ∀ n : ℕ, n ≤ 7 → ∀ p ∈ (List.range' 1 n).permutations', (peaks p).length ≤ 5 := by
    intro m hm
    interval_cases m <;> decide
  have hRgen : ∀ n : ℕ, n ≤ 7 → ∀ p ∈ (List.range' 1 n).permutations',
      (peaks (runsort p)).length ≤ 5 := by
    intro m hm
    interval_cases m <;> decide
  by_cases hk : k ≤ 5
  · interval_cases n <;> interval_cases k <;> decide
  · have hk6 : 6 ≤ k := by omega
    have hp := hPgen n hn
    have hr := hRgen n hn
    have e1 : ((List.range' 1 n).permutations'.filter (fun p => (peaks p).length = k)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro a ha h
      simp only [decide_eq_true_eq] at h
      have := hp a ha
      omega
    have e2 : ((List.range' 1 n).permutations'.filter
        (fun p => (peaks (runsort p)).length = k)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro a ha h
      simp only [decide_eq_true_eq] at h
      have := hr a ha
      omega
    omega

