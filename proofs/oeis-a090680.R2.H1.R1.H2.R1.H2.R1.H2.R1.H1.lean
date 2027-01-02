import OMAReductions.R_oeis_a090680_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a090680.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a090680.R2.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 5200 < n → n ≤ 10400 → Even n →     ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

-- Source: https://oeis.org/A090680 and https://oeis.org/A033677
-- Statement by @eltociear, initial reduction by @hafidh561.
-- The divisor bound and prime-chain idea follow the preceding interval by
-- @jdehorty (Justin Dehorty, with Codex), which also credits @AIandLabor.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/407336

open OMA.S_oeis_a090680

private def Covered (a : ℕ) : Prop :=
  ∀ n : ℕ, a ≤ n → n ≤ 10400 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + 73

-- aからpの直前まで同じ素数pを使い、p以降は次の区間に任せる。
private theorem extendCover {a : ℕ} (p : ℕ) (hp : p.Prime) (gap : p < a + 73)
    (tail : Covered p) : Covered a := by
  intro n ha hn
  rcases lt_or_ge n p with h | h
  · exact ⟨p, hp, h, lt_of_lt_of_le gap (Nat.add_le_add_right ha 73)⟩
  · exact tail n h hn

set_option maxHeartbeats 2400000 in
private theorem cover : Covered 5201 := by
  refine extendCover 5261 (by norm_num) (by decide) ?_
  refine extendCover 5323 (by norm_num) (by decide) ?_
  refine extendCover 5393 (by norm_num) (by decide) ?_
  refine extendCover 5449 (by norm_num) (by decide) ?_
  refine extendCover 5519 (by norm_num) (by decide) ?_
  refine extendCover 5581 (by norm_num) (by decide) ?_
  refine extendCover 5651 (by norm_num) (by decide) ?_
  refine extendCover 5717 (by norm_num) (by decide) ?_
  refine extendCover 5783 (by norm_num) (by decide) ?_
  refine extendCover 5851 (by norm_num) (by decide) ?_
  refine extendCover 5903 (by norm_num) (by decide) ?_
  refine extendCover 5953 (by norm_num) (by decide) ?_
  refine extendCover 6011 (by norm_num) (by decide) ?_
  refine extendCover 6079 (by norm_num) (by decide) ?_
  refine extendCover 6143 (by norm_num) (by decide) ?_
  refine extendCover 6211 (by norm_num) (by decide) ?_
  refine extendCover 6277 (by norm_num) (by decide) ?_
  refine extendCover 6343 (by norm_num) (by decide) ?_
  refine extendCover 6397 (by norm_num) (by decide) ?_
  refine extendCover 6451 (by norm_num) (by decide) ?_
  refine extendCover 6521 (by norm_num) (by decide) ?_
  refine extendCover 6581 (by norm_num) (by decide) ?_
  refine extendCover 6637 (by norm_num) (by decide) ?_
  refine extendCover 6703 (by norm_num) (by decide) ?_
  refine extendCover 6763 (by norm_num) (by decide) ?_
  refine extendCover 6833 (by norm_num) (by decide) ?_
  refine extendCover 6899 (by norm_num) (by decide) ?_
  refine extendCover 6967 (by norm_num) (by decide) ?_
  refine extendCover 7027 (by norm_num) (by decide) ?_
  refine extendCover 7079 (by norm_num) (by decide) ?_
  refine extendCover 7129 (by norm_num) (by decide) ?_
  refine extendCover 7193 (by norm_num) (by decide) ?_
  refine extendCover 7253 (by norm_num) (by decide) ?_
  refine extendCover 7321 (by norm_num) (by decide) ?_
  refine extendCover 7369 (by norm_num) (by decide) ?_
  refine extendCover 7433 (by norm_num) (by decide) ?_
  refine extendCover 7499 (by norm_num) (by decide) ?_
  refine extendCover 7561 (by norm_num) (by decide) ?_
  refine extendCover 7621 (by norm_num) (by decide) ?_
  refine extendCover 7691 (by norm_num) (by decide) ?_
  refine extendCover 7759 (by norm_num) (by decide) ?_
  refine extendCover 7829 (by norm_num) (by decide) ?_
  refine extendCover 7883 (by norm_num) (by decide) ?_
  refine extendCover 7951 (by norm_num) (by decide) ?_
  refine extendCover 8017 (by norm_num) (by decide) ?_
  refine extendCover 8087 (by norm_num) (by decide) ?_
  refine extendCover 8147 (by norm_num) (by decide) ?_
  refine extendCover 8209 (by norm_num) (by decide) ?_
  refine extendCover 8273 (by norm_num) (by decide) ?_
  refine extendCover 8329 (by norm_num) (by decide) ?_
  refine extendCover 8389 (by norm_num) (by decide) ?_
  refine extendCover 8447 (by norm_num) (by decide) ?_
  refine extendCover 8513 (by norm_num) (by decide) ?_
  refine extendCover 8581 (by norm_num) (by decide) ?_
  refine extendCover 8647 (by norm_num) (by decide) ?_
  refine extendCover 8713 (by norm_num) (by decide) ?_
  refine extendCover 8783 (by norm_num) (by decide) ?_
  refine extendCover 8849 (by norm_num) (by decide) ?_
  refine extendCover 8893 (by norm_num) (by decide) ?_
  refine extendCover 8963 (by norm_num) (by decide) ?_
  refine extendCover 9029 (by norm_num) (by decide) ?_
  refine extendCover 9091 (by norm_num) (by decide) ?_
  refine extendCover 9161 (by norm_num) (by decide) ?_
  refine extendCover 9227 (by norm_num) (by decide) ?_
  refine extendCover 9293 (by norm_num) (by decide) ?_
  refine extendCover 9349 (by norm_num) (by decide) ?_
  refine extendCover 9419 (by norm_num) (by decide) ?_
  refine extendCover 9479 (by norm_num) (by decide) ?_
  refine extendCover 9547 (by norm_num) (by decide) ?_
  refine extendCover 9613 (by norm_num) (by decide) ?_
  refine extendCover 9679 (by norm_num) (by decide) ?_
  refine extendCover 9749 (by norm_num) (by decide) ?_
  refine extendCover 9817 (by norm_num) (by decide) ?_
  refine extendCover 9887 (by norm_num) (by decide) ?_
  refine extendCover 9949 (by norm_num) (by decide) ?_
  refine extendCover 10009 (by norm_num) (by decide) ?_
  refine extendCover 10079 (by norm_num) (by decide) ?_
  refine extendCover 10141 (by norm_num) (by decide) ?_
  refine extendCover 10211 (by norm_num) (by decide) ?_
  refine extendCover 10273 (by norm_num) (by decide) ?_
  refine extendCover 10343 (by norm_num) (by decide) ?_
  refine extendCover 10399 (by norm_num) (by decide) ?_
  refine extendCover 10463 (by norm_num) (by decide) ?_
  intro n hl hu
  omega

theorem OMA.solution : OMA.R_oeis_a090680_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  have hs : {d : ℕ | d ∣ n ∧ n ≤ d * d}.Nonempty :=
    ⟨n, dvd_refl _, Nat.le_mul_of_pos_right _ (by omega)⟩
  have mem : A033677 n ∣ n ∧ n ≤ A033677 n * A033677 n := Nat.sInf_mem hs
  have bound : 73 ≤ A033677 n := by
    by_contra! h
    have hle : A033677 n ≤ 72 := by omega
    have := mem.2.trans (Nat.mul_le_mul hle hle)
    omega
  obtain ⟨p, hp, h₁, h₂⟩ := cover n hlo hhi
  exact ⟨p, hp, h₁, lt_of_lt_of_le h₂ (Nat.add_le_add_left bound n)⟩
