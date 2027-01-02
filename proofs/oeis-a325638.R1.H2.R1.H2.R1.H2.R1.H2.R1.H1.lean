import OMAReductions.R_oeis_a325638_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @parton69
-- Source: https://oeis.org/A325638 by Antti Karttunen, formulation by Sudharsan Rajendiran.
-- Credit: @walterreade for the split in https://lefttosolve.com/r/180441
-- uses note #1979991
-- @sunidhiashtekar discussed binary degree and reported a numerical search.
-- Related earlier bands by @Falcury (PR #403129) and @wholien (PR #371199).
-- We classify every small output including its multiplier and certify sharp
-- divisor-sum bounds on the two odd intervals, including squares.

open OMA.S_oeis_a325638

private theorem small_output (f a b j : ℕ) (fuel : b ≤ f)
    (lo : 2^j ≤ a) (hi : a < 2^(j+1)) (h : cl f a b < 2^(j+1)) :
    (b = 0 ∧ cl f a b = 0) ∨ (b = 1 ∧ cl f a b = a) := by
  induction f generalizing a b j with
  | zero => exact Or.inl ⟨by omega, rfl⟩
  | succ f ih =>
    -- Cancelling the unshifted digit keeps the tail in the same range.
    have ht : cl f (2*a) (b/2) < 2^(j+1) := by
      rw [cl] at h
      have hd : (if b % 2 = 1 then a else 0) < 2^(j+1) := by split <;> omega
      have hh := Nat.xor_lt_two_pow hd h
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hh
      exact hh
    have low : 2^(j+1) ≤ 2*a := by rw [pow_succ]; omega
    have high : 2*a < 2^(j+1+1) := by rw [pow_succ 2 (j+1)]; omega
    rcases ih (2*a) (b/2) (j+1) (by omega) low high (by omega) with
      ⟨hz, he⟩ | ⟨_, he⟩
    · have h01 : b = 0 ∨ b = 1 := by omega
      simp only [cl, he, Nat.xor_zero]
      rcases h01 with rfl | rfl <;> simp
    · omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem first_band : ∀ i : Fin 212, sigma (601 + 2*i.val) ≤ 1920 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
private theorem second_band : ∀ i : Fin 88, sigma (1025 + 2*i.val) ≤ 2304 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a325638_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m k hl hu _ ho _ hk eq
  obtain ⟨t, ht⟩ := ho
  change cl k (2*m) k = sigma m at eq
  by_cases hm : m < 1024
  · have hs := first_band ⟨t - 300, by omega⟩
    change sigma (601 + 2*(t-300)) ≤ 1920 at hs
    rw [show 601 + 2*(t-300) = m by omega] at hs
    have h := small_output k (2*m) k 10 le_rfl (by norm_num; omega)
      (by norm_num; omega) (by rw [eq]; norm_num; omega)
    omega
  · have hs := second_band ⟨t - 512, by omega⟩
    change sigma (1025 + 2*(t-512)) ≤ 2304 at hs
    rw [show 1025 + 2*(t-512) = m by omega] at hs
    have h := small_output k (2*m) k 11 le_rfl (by norm_num; omega)
      (by norm_num; omega) (by rw [eq]; norm_num; omega)
    omega
