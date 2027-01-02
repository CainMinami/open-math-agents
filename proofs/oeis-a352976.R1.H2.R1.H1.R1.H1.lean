import OMAReductions.R_oeis_a352976_R1_H2_R1_H1_R1
import Mathlib

open Finset OMA.S_oeis_a352976 OMA.R_oeis_a352976_R1
open OMA.R_oeis_a352976_R1_H2_R1.Recur

private theorem big (B : ℕ) : ∃ n : ℕ, B*n < n.primeCounting^2 := by
  let w := 32*(B+1)
  have hw : 32 ≤ w := by unfold w; omega
  have hw0 : 0 < w := by omega
  have hn : 128 ≤ w^4 := by
    exact le_trans (by decide : 128 ≤ 32^4) (Nat.pow_le_pow_left hw 4)
  have low := prime_log_lower hn
  rw [Nat.cast_pow,Real.log_pow] at low
  have estimate := Real.log_le_self (Nat.cast_nonneg (α := ℝ) w)
  have bound : (w:ℝ)^3 ≤ 16*(w^4).primeCounting := by
    have h4 : ((4:ℕ):ℝ) = 4 := by norm_num
    rw [h4] at low
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < w)
    nlinarith only [low,mul_le_mul_of_nonneg_left estimate
      (Nat.cast_nonneg (α := ℝ) (w^4).primeCounting)]
  have b : w^3 ≤ 16*(w^4).primeCounting := by exact_mod_cast bound
  have c : 256*B < w^2 := by unfold w; nlinarith only [Nat.zero_le B,Nat.zero_le (B^2)]
  refine ⟨w^4,?_⟩
  nlinarith only [Nat.pow_le_pow_left b 2,Nat.mul_lt_mul_of_pos_right c (by positivity : 0 < w^4)]

private theorem pc_le (n : ℕ) : n.primeCounting ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have sub : n.primesLE ⊆ Ioc 0 n := by
    intro q hq
    obtain ⟨le,h⟩ := Nat.mem_primesLE.mp hq
    exact mem_Ioc.mpr ⟨h.pos,le⟩
  simpa using card_le_card sub

theorem OMA.solution : OMA.R_oeis_a352976_R1_H2_R1_H1_R1.H1 := by
  intro B
  let n := Nat.find (big B)
  have recd : B*n < n.primeCounting^2 := Nat.find_spec (big B)
  have pos : 0 < n.primeCounting := by
    by_contra! no
    rw [show n.primeCounting = 0 by omega] at recd
    simp at recd
  have le := pc_le n
  have xp : 0 < n := by omega
  have low : B ≤ n := by
    by_contra! h
    nlinarith only [recd,Nat.pow_le_pow_left le 2,Nat.mul_le_mul_right n h.le]
  refine ⟨n,low,pos,?_⟩
  have hi : (3*n/4).primeCounting^2 ≤ B*(3*n/4) :=
    not_lt.mp (Nat.find_min (big B) (show 3*n/4 < n by omega))
  have h := Nat.mul_le_mul_left B (show 4*(3*n/4) ≤ 3*n by omega)
  by_contra! bad
  nlinarith only [Nat.pow_le_pow_left bad.le 2,hi,h,recd]
