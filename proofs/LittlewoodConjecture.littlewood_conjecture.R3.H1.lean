import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R3

/-
# Littlewood Conjecture for Well-Approximable Numbers

Proves `H1`: if `α, β ∈ (0, 1)` are irrational and at least one of `α, β` is not badly
approximable (i.e. `inf_{n ≥ 1} n * distToNearestInt (n * α) = 0`), then
`liminf n * distToNearestInt (n * α) * distToNearestInt (n * β) = 0`.

Proof: For any `ε > 0` and `N₀ : ℕ`, positivity of `n * distToNearestInt (n * α)` for all
`1 ≤ n < N₀` (since `α` is irrational) yields a positive lower bound `m₀` on `{1, ..., N₀ - 1}`.
Choosing `n ≥ 1` with `n * distToNearestInt (n * α) < min (2 * ε) m₀` forces `N₀ ≤ n` and
`n * distToNearestInt (n * α) * distToNearestInt (n * β) ≤ (2 * ε) * (1 / 2) = ε`.
-/

open Filter LittlewoodConjecture
open OMA.R_LittlewoodConjecture_littlewood_conjecture_R3

private lemma well_approx_left {α β : ℝ} (hα : Irrational α)
    (hwell : ∀ c : ℝ, 0 < c → ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) * distToNearestInt (n * α) < c) :
    atTop.liminf (fun (n : ℕ) ↦ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) = 0 := by
  apply liminf_eq_zero_of_frequently_le_r3
  · intro n
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (distToNearestInt_nonneg _))
      (distToNearestInt_nonneg _)
  · intro ε hε N₀
    -- Find a positive lower bound c ≤ 2 * ε strictly below n * ‖nα‖ for all 1 ≤ n < N₀
    have hex_c : ∃ c : ℝ, 0 < c ∧ c ≤ 2 * ε ∧
        ∀ n : ℕ, 1 ≤ n → n < N₀ → c ≤ (n : ℝ) * distToNearestInt (n * α) := by
      let S : Finset ℕ := (Finset.range N₀).filter (fun n => 1 ≤ n)
      by_cases hS : S.Nonempty
      · obtain ⟨k₀, hk₀_mem, hk₀_min⟩ :=
          Finset.exists_min_image S (fun n => (n : ℝ) * distToNearestInt (n * α)) hS
        have hk₀_ge : 1 ≤ k₀ := (Finset.mem_filter.mp hk₀_mem).2
        have hk₀_pos : 0 < (k₀ : ℝ) * distToNearestInt (k₀ * α) :=
          mul_pos (by positivity) (distToNearestInt_pos_of_irrational_r3 hα hk₀_ge)
        refine ⟨min (2 * ε) ((k₀ : ℝ) * distToNearestInt (k₀ * α)),
          lt_min (by linarith) hk₀_pos, min_le_left _ _, ?_⟩
        intro n hn1 hnN
        have hn_mem : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hn1⟩
        exact le_trans (min_le_right _ _) (hk₀_min n hn_mem)
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        refine ⟨2 * ε, by linarith, le_rfl, ?_⟩
        intro n hn1 hnN
        have hn_mem : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hn1⟩
        rw [hS] at hn_mem
        exact False.elim (Finset.notMem_empty n hn_mem)
    obtain ⟨c, hc_pos, hc_le, hc_below⟩ := hex_c
    obtain ⟨n, hn1, hn_lt⟩ := hwell c hc_pos
    have hn_ge : N₀ ≤ n := by
      by_contra hlt
      push Not at hlt
      have := hc_below n hn1 hlt
      linarith
    refine ⟨n, hn_ge, ?_⟩
    have hhalf : distToNearestInt (n * β) ≤ 1 / 2 := distToNearestInt_le_half_r3 _
    have hnn : 0 ≤ (n : ℝ) * distToNearestInt (n * α) :=
      mul_nonneg (Nat.cast_nonneg n) (distToNearestInt_nonneg _)
    calc (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)
        ≤ (n : ℝ) * distToNearestInt (n * α) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hhalf hnn
      _ ≤ (2 * ε) * (1 / 2) := by linarith
      _ = ε := by ring

theorem OMA.solution : OMA.R_LittlewoodConjecture_littlewood_conjecture_R3.H1 := by
  intro α β hα hβ _ _ hwell
  rcases hwell with hα_w | hβ_w
  · exact well_approx_left hα hα_w
  · have hswap : (fun (n : ℕ) ↦ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) =
        (fun (n : ℕ) ↦ (n : ℝ) * distToNearestInt (n * β) * distToNearestInt (n * α)) := by
      ext n; ring
    rw [hswap]
    exact well_approx_left hβ hβ_w
