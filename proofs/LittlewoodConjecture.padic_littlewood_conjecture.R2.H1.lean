import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R2
import Mathlib.NumberTheory.Padics.PadicNorm

/-
Proof of H1 of LittlewoodConjecture.padic_littlewood_conjecture.R2:
If `α ∈ (0, 1 / 2)` is an irrational that is not badly approximable, then the p-adic
Littlewood conjecture holds for `(α, p)` since `padicNorm p n ≤ 1` for all `n : ℕ`.
-/

open Filter

private lemma distToNearestInt_nonneg_p2 (x : ℝ) : 0 ≤ distToNearestInt x :=
  abs_nonneg _

private lemma distToNearestInt_pos_of_irrational_p2 {α : ℝ} (hα : Irrational α)
    {n : ℕ} (hn : 1 ≤ n) : 0 < distToNearestInt ((n : ℝ) * α) := by
  have hne : (n : ℝ) * α - (round ((n : ℝ) * α) : ℝ) ≠ 0 := by
    intro h0
    apply hα
    refine ⟨(round ((n : ℝ) * α) : ℚ) / (n : ℚ), ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [div_eq_iff hn0]
    linarith
  exact abs_pos.mpr hne

private lemma liminf_eq_zero_of_frequently_le_p2 (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n ≤ ε) :
    atTop.liminf f = 0 := by
  have hbdd : atTop.IsBoundedUnder (· ≥ ·) f :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hf0)⟩
  have hcobdd : atTop.IsCoboundedUnder (· ≥ ·) f := by
    refine ⟨1, fun b hb => ?_⟩
    rw [eventually_map, eventually_atTop] at hb
    obtain ⟨N, hN⟩ := hb
    obtain ⟨n, hn, hfn⟩ := hfreq 1 one_pos N
    exact le_trans (hN n hn) hfn
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    exact Filter.liminf_le_of_frequently_le (frequently_atTop.mpr (hfreq ε hε)) hbdd
  · exact Filter.le_liminf_of_le hcobdd (Eventually.of_forall hf0)

theorem OMA.solution : OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R2.H1 := by
  intro α p hp hα _ _ hnotbad
  have : Fact p.Prime := ⟨hp⟩
  apply liminf_eq_zero_of_frequently_le_p2
  · intro n
    have hpn : (0 : ℝ) ≤ (padicNorm p (n : ℚ) : ℝ) := by
      exact_mod_cast padicNorm.nonneg (p := p) (n : ℚ)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hpn) (distToNearestInt_nonneg_p2 _)
  · intro ε hε N₀
    let S : Finset ℕ := (Finset.range N₀).filter (fun k => 1 ≤ k)
    have hδ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
        ∀ k : ℕ, 1 ≤ k → k < N₀ → δ ≤ (k : ℝ) * distToNearestInt ((k : ℝ) * α) := by
      by_cases hS : S.Nonempty
      · let f : ℕ → ℝ := fun k => (k : ℝ) * distToNearestInt ((k : ℝ) * α)
        obtain ⟨k₀, hk₀S, hk₀min⟩ := S.exists_min_image f hS
        have hk₀1 : 1 ≤ k₀ := (Finset.mem_filter.mp hk₀S).2
        have hfk₀_pos : 0 < f k₀ := by
          dsimp only [f]
          exact mul_pos (Nat.cast_pos.mpr (by omega))
            (distToNearestInt_pos_of_irrational_p2 hα hk₀1)
        refine ⟨min ε (f k₀), lt_min hε hfk₀_pos, min_le_left _ _, ?_⟩
        intro k hk1 hklt
        have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hk1⟩
        exact le_trans (min_le_right _ _) (hk₀min k hkS)
      · refine ⟨ε, hε, le_rfl, ?_⟩
        intro k hk1 hklt
        exfalso
        exact hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hk1⟩⟩
    rcases hδ with ⟨δ, hδpos, hδε, hδsmall⟩
    have hnot : ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) * distToNearestInt ((n : ℝ) * α) < δ := by
      by_contra hall
      push Not at hall
      exact hnotbad ⟨δ, hδpos, hall⟩
    rcases hnot with ⟨n, hn1, hnlt⟩
    have hn_ge : N₀ ≤ n := by
      by_contra hlt
      push Not at hlt
      have hge := hδsmall n hn1 hlt
      linarith
    have hpn_le : (padicNorm p (n : ℚ) : ℝ) ≤ 1 := by
      exact_mod_cast padicNorm.of_nat (p := p) n
    refine ⟨n, hn_ge, ?_⟩
    have hmul_le : (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) * distToNearestInt ((n : ℝ) * α) ≤
        (n : ℝ) * 1 * distToNearestInt ((n : ℝ) * α) := by
      apply mul_le_mul_of_nonneg_right _ (distToNearestInt_nonneg_p2 _)
      exact mul_le_mul_of_nonneg_left hpn_le (Nat.cast_nonneg n)
    linarith
