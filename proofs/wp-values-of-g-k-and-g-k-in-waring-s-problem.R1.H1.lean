import OMAReductions.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1
import Mathlib

namespace OMA.WaringElementary

open OMA.S_wp_values_of_g_k_and_g_k_in_waring_s_problem

theorem mono {k s t n : ℕ} (hst : s ≤ t) (h : IsSumOfPowers k s n) : IsSumOfPowers k t n := by
  obtain ⟨l, hl, hs⟩ := h
  exact ⟨l, hl.trans hst, hs⟩

/-- `n` is a sum of `n` copies of `1 ^ k`. -/
theorem ones (k n : ℕ) : IsSumOfPowers k n n :=
  ⟨List.replicate n 1, by simp, by simp⟩

theorem single (n : ℕ) : IsSumOfPowers 1 1 n :=
  ⟨[n], by simp, by simp⟩

theorem not_zero {k n : ℕ} (hn : 0 < n) : ¬ IsSumOfPowers k 0 n := by
  rintro ⟨l, hl, hs⟩
  rcases l with _ | ⟨a, t⟩
  · simp only [List.map_nil, List.sum_nil] at hs
    omega
  · simp only [List.length_cons] at hl
    omega

/-- Lagrange's four square theorem in this language. -/
theorem four (n : ℕ) : IsSumOfPowers 2 4 n := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  refine ⟨[a, b, c, d], by simp, ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [← h]
  ring

theorem sq_mod_eight (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  obtain ⟨m, hm, e⟩ : ∃ m, m < 8 ∧ x % 8 = m := ⟨x % 8, Nat.mod_lt _ (by norm_num), rfl⟩
  rw [Nat.pow_mod, e]
  interval_cases m <;> decide

/-- A number congruent to `7` modulo `8` is not a sum of at most three squares. -/
theorem not_three {n : ℕ} (hn : n % 8 = 7) : ¬ IsSumOfPowers 2 3 n := by
  rintro ⟨l, hl, hs⟩
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, t⟩⟩⟩⟩
  · simp only [List.map_nil, List.sum_nil] at hs
    omega
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have ha := sq_mod_eight a
    generalize a ^ 2 = A at ha hs
    omega
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have ha := sq_mod_eight a
    have hb := sq_mod_eight b
    generalize a ^ 2 = A at ha hs
    generalize b ^ 2 = B at hb hs
    omega
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have ha := sq_mod_eight a
    have hb := sq_mod_eight b
    have hc := sq_mod_eight c
    generalize a ^ 2 = A at ha hs
    generalize b ^ 2 = B at hb hs
    generalize c ^ 2 = C at hc hs
    omega
  · simp only [List.length_cons] at hl
    omega

theorem g_one : g 1 = 1 := by
  unfold g
  have h1 : (1 : ℕ) ∈ {s : ℕ | ∀ n : ℕ, 0 < n → IsSumOfPowers 1 s n} := fun n _ => single n
  apply le_antisymm (Nat.sInf_le h1)
  apply le_csInf ⟨1, h1⟩
  intro s hs
  by_contra hlt
  have h0 : s = 0 := by omega
  subst h0
  exact not_zero (k := 1) (by norm_num : 0 < 1) (hs 1 (by norm_num))

theorem G_one : G 1 = 1 := by
  unfold G
  have h1 : (1 : ℕ) ∈ {s : ℕ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsSumOfPowers 1 s n} :=
    ⟨0, fun n _ => single n⟩
  apply le_antisymm (Nat.sInf_le h1)
  apply le_csInf ⟨1, h1⟩
  rintro s ⟨N, hN⟩
  by_contra hlt
  have h0 : s = 0 := by omega
  subst h0
  exact not_zero (k := 1) (by omega : 0 < N + 1) (hN (N + 1) (by omega))

theorem g_two : g 2 = 4 := by
  unfold g
  have h4 : (4 : ℕ) ∈ {s : ℕ | ∀ n : ℕ, 0 < n → IsSumOfPowers 2 s n} := fun n _ => four n
  apply le_antisymm (Nat.sInf_le h4)
  apply le_csInf ⟨4, h4⟩
  intro s hs
  by_contra hlt
  exact not_three (n := 7) (by norm_num) (mono (by omega) (hs 7 (by norm_num)))

theorem G_two : G 2 = 4 := by
  unfold G
  have h4 : (4 : ℕ) ∈ {s : ℕ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsSumOfPowers 2 s n} :=
    ⟨0, fun n _ => four n⟩
  apply le_antisymm (Nat.sInf_le h4)
  apply le_csInf ⟨4, h4⟩
  rintro s ⟨N, hN⟩
  by_contra hlt
  exact not_three (n := 8 * N + 7) (by omega) (mono (by omega) (hN (8 * N + 7) (by omega)))

/-- `G k ≤ g k`: every `s` that works for all positive integers works eventually, and if some
`s` works eventually then padding with ones gives an `s` that works for all positive integers. -/
theorem G_le_g (k : ℕ) : G k ≤ g k := by
  unfold G g
  by_cases hne : ({s : ℕ | ∀ n : ℕ, 0 < n → IsSumOfPowers k s n} : Set ℕ).Nonempty
  · apply Nat.sInf_le
    have hm := Nat.sInf_mem hne
    exact ⟨1, fun n hn => hm n (by omega)⟩
  · have hG : ¬ ({s : ℕ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsSumOfPowers k s n} : Set ℕ).Nonempty := by
      rintro ⟨s, N, hN⟩
      apply hne
      refine ⟨max s N, fun n _ => ?_⟩
      by_cases hnN : N ≤ n
      · exact mono (le_max_left _ _) (hN n hnN)
      · exact mono (le_of_lt (lt_of_lt_of_le (not_le.mp hnN) (le_max_right _ _))) (ones k n)
    rw [Set.not_nonempty_iff_eq_empty.mp hG, Nat.sInf_empty]
    exact Nat.zero_le _

end OMA.WaringElementary

theorem OMA.solution : OMA.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1.H1 :=
  ⟨OMA.WaringElementary.g_one, OMA.WaringElementary.g_two, OMA.WaringElementary.G_one,
    OMA.WaringElementary.G_two, OMA.WaringElementary.G_le_g⟩
