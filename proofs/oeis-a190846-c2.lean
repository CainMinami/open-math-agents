import OMAStatements.S_oeis_a190846_c2
import Mathlib

open OMA.S_oeis_a190846_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a190846_c2.main := by
  intro b r hb hr
  obtain ⟨hd, hsf, hmax⟩ := hr
  have hp : 0 < b + 1 := by omega
  have hden : 0 < 2 * (b + 1) := by omega
  have hm : 0 < b * (b + 1) := Nat.mul_pos (by omega) hp
  have good (hs : squarefree (b * (b + 1))) : rounded b r = b := by
    have he : r = b * (b + 1) :=
      le_antisymm (Nat.le_of_dvd hm hd) (hmax _ dvd_rfl hs)
    rw [he]
    unfold rounded
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hden).2
      nlinarith
    · apply (Nat.le_div_iff_mul_le hden).2
      nlinarith
  have bad (hs : ¬ squarefree (b * (b + 1))) : 2 * rounded b r ≤ b + 1 := by
    obtain ⟨k, hk⟩ := hd
    have hk0 : k ≠ 0 := by
      intro hz
      simp [hz] at hk
      omega
    have hk1 : k ≠ 1 := by
      intro ho
      simp [ho] at hk
      exact hs (hk.symm ▸ hsf)
    have hkr : r * 2 ≤ b * (b + 1) := by
      rw [hk]
      exact Nat.mul_le_mul_left r (by omega)
    have hbound : (2 * rounded b r) * (b + 1) ≤ (b + 1) * (b + 1) := by
      have hfloor := Nat.div_mul_le_self (2 * r + (b + 1)) (2 * (b + 1))
      change rounded b r * (2 * (b + 1)) ≤ 2 * r + (b + 1) at hfloor
      calc
        (2 * rounded b r) * (b + 1) = rounded b r * (2 * (b + 1)) := by ring
        _ ≤ 2 * r + (b + 1) := hfloor
        _ ≤ (b + 1) * (b + 1) := by nlinarith
    exact Nat.le_of_mul_le_mul_right hbound hp
  refine ⟨⟨?_, good⟩, bad, ?_⟩
  · intro he
    by_contra hs
    have h := bad hs
    omega
  · unfold rounded
    constructor
    · intro hz
      have h : (2 * r + (b + 1)) / (2 * (b + 1)) < 1 := by omega
      have hh := (Nat.div_lt_iff_lt_mul hden).1 h
      omega
    · intro hr0
      have hh : 2 * r + (b + 1) < 1 * (2 * (b + 1)) := by omega
      have h := (Nat.div_lt_iff_lt_mul hden).2 hh
      exact Nat.lt_one_iff.mp h
