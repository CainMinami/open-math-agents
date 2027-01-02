import OMAReductions.R_oeis_a305931_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a305931_R1_H2_R1.H1 := by
  intro k hk heq
  subst heq
  have s1 : 3 ^ 1 % 100 = 3 := by decide
  have s2 : 3 ^ 2 % 100 = 9 := by decide
  have s4 : 3 ^ 4 % 100 = 81 := by
    rw [show 3 ^ 4 = 3 ^ (2 + 2) by rfl, pow_add, Nat.mul_mod, s2]
  have s8 : 3 ^ 8 % 100 = 61 := by
    rw [show 3 ^ 8 = 3 ^ (4 + 4) by rfl, pow_add, Nat.mul_mod, s4]
  have s16 : 3 ^ 16 % 100 = 21 := by
    rw [show 3 ^ 16 = 3 ^ (8 + 8) by rfl, pow_add, Nat.mul_mod, s8]
  have s32 : 3 ^ 32 % 100 = 41 := by
    rw [show 3 ^ 32 = 3 ^ (16 + 16) by rfl, pow_add, Nat.mul_mod, s16]
  have s64 : 3 ^ 64 % 100 = 81 := by
    rw [show 3 ^ 64 = 3 ^ (32 + 32) by rfl, pow_add, Nat.mul_mod, s32]
  have s128 : 3 ^ 128 % 100 = 61 := by
    rw [show 3 ^ 128 = 3 ^ (64 + 64) by rfl, pow_add, Nat.mul_mod, s64]
  have s256 : 3 ^ 256 % 100 = 21 := by
    rw [show 3 ^ 256 = 3 ^ (128 + 128) by rfl, pow_add, Nat.mul_mod, s128]
  have s512 : 3 ^ 512 % 100 = 41 := by
    rw [show 3 ^ 512 = 3 ^ (256 + 256) by rfl, pow_add, Nat.mul_mod, s256]
  have s1024 : 3 ^ 1024 % 100 = 81 := by
    rw [show 3 ^ 1024 = 3 ^ (512 + 512) by rfl, pow_add, Nat.mul_mod, s512]
  have s2048 : 3 ^ 2048 % 100 = 61 := by
    rw [show 3 ^ 2048 = 3 ^ (1024 + 1024) by rfl, pow_add, Nat.mul_mod, s1024]
  have s4096 : 3 ^ 4096 % 100 = 21 := by
    rw [show 3 ^ 4096 = 3 ^ (2048 + 2048) by rfl, pow_add, Nat.mul_mod, s2048]
  have s8192 : 3 ^ 8192 % 100 = 41 := by
    rw [show 3 ^ 8192 = 3 ^ (4096 + 4096) by rfl, pow_add, Nat.mul_mod, s4096]
  have s16384 : 3 ^ 16384 % 100 = 81 := by
    rw [show 3 ^ 16384 = 3 ^ (8192 + 8192) by rfl, pow_add, Nat.mul_mod, s8192]
  have s32768 : 3 ^ 32768 % 100 = 61 := by
    rw [show 3 ^ 32768 = 3 ^ (16384 + 16384) by rfl, pow_add, Nat.mul_mod, s16384]
  have a1 : (3 ^ 1 * 3 ^ 16) % 100 = 63 := by
    rw [Nat.mul_mod, s1, s16]
  have a2 : (3 ^ 1 * 3 ^ 16 * 3 ^ 64) % 100 = 3 := by
    rw [Nat.mul_mod, a1, s64]
  have a3 : (3 ^ 1 * 3 ^ 16 * 3 ^ 64 * 3 ^ 256) % 100 = 63 := by
    rw [Nat.mul_mod, a2, s256]
  have a4 : (3 ^ 1 * 3 ^ 16 * 3 ^ 64 * 3 ^ 256 * 3 ^ 512) % 100 = 83 := by
    rw [Nat.mul_mod, a3, s512]
  have a5 : (3 ^ 1 * 3 ^ 16 * 3 ^ 64 * 3 ^ 256 * 3 ^ 512 * 3 ^ 16384) % 100 = 23 := by
    rw [Nat.mul_mod, a4, s16384]
  have a6 : (3 ^ 1 * 3 ^ 16 * 3 ^ 64 * 3 ^ 256 * 3 ^ 512 * 3 ^ 16384 * 3 ^ 32768) % 100 = 3 := by
    rw [Nat.mul_mod, a5, s32768]
  have u1 : 3 ^ (1 + 16) % 100 = 63 := by
    rw [pow_add]
    exact a1
  have u2 : 3 ^ (1 + 16 + 64) % 100 = 3 := by
    rw [pow_add, Nat.mul_mod, u1, s64]
  have u3 : 3 ^ (1 + 16 + 64 + 256) % 100 = 63 := by
    rw [pow_add, Nat.mul_mod, u2, s256]
  have u4 : 3 ^ (1 + 16 + 64 + 256 + 512) % 100 = 83 := by
    rw [pow_add, Nat.mul_mod, u3, s512]
  have u5 : 3 ^ (1 + 16 + 64 + 256 + 512 + 16384) % 100 = 23 := by
    rw [pow_add, Nat.mul_mod, u4, s16384]
  have u6 : 3 ^ (1 + 16 + 64 + 256 + 512 + 16384 + 32768) % 100 = 3 := by
    rw [pow_add, Nat.mul_mod, u5, s32768]
  have e : 50001 = 1 + 16 + 64 + 256 + 512 + 16384 + 32768 := by decide
  have hmod : 3 ^ 50001 % 100 = 3 := by
    rw [e]
    exact u6
  have h10 : 10 ≤ 3 ^ 50001 := by
    have h5 : 10 ≤ 3 ^ 5 := by decide
    exact h5.trans (pow_le_pow_right' (by decide : (1 : ℕ) ≤ 3) (by omega : 5 ≤ 50001))
  have hdiv : 3 ^ 50001 / 10 % 10 = 0 := by omega
  have h : ∃ j < 120, 10 ^ j ≤ 3 ^ 50001 ∧ 3 ^ 50001 / 10 ^ j % 10 = 0 :=
    ⟨1, by decide, by simpa using h10, by simpa using hdiv⟩
  obtain ⟨j, -, a, b⟩ := h
  have l := (Nat.lt_digits_length_iff (by norm_num) _).2 a
  have := List.getElem_mem l
  rwa [← List.getD_eq_getElem _ 0 l, Nat.getD_digits _ _ (by norm_num), b] at this
