import OMAReductions.R_oeis_a334086_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a334086 (Rep)
open OMA.R_oeis_a334086_R1_H2_R1
open Finset

private theorem triD (x : ℕ) :
    8 * (x*(x+1)/2) + 1 = (2*x+1)^2 := by
  have hz : x*(x+1)%2 = 0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · simp [h]
    · simp [show (x+1)%2 = 0 by omega]
  have h : 2*(x*(x+1)/2) = x*(x+1) := by omega
  nlinarith

private theorem liftD (n m d : ℕ) (ho : Odd d)
    (he : 4*n+1 = d^4*(4*m+1)) (hm : Rep m) : Rep n := by
  obtain ⟨x,y,z,rfl⟩ := hm
  obtain ⟨s,hs⟩ := (ho.pow (n := 2)).mul (show Odd (2*y+1) from ⟨y,rfl⟩)
  obtain ⟨t,ht⟩ := (ho.pow (n := 2)).mul (show Odd (2*z+1) from ⟨z,rfl⟩)
  refine ⟨d*x,s,t,?_⟩
  have h1 := triD s
  have h2 := triD t
  rw [← hs] at h1
  rw [← ht] at h2
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 8 by decide)
  linear_combination (norm := ring_nf) 2*he - h1 - h2 + d^4*(triD y) + d^4*(triD z)

theorem OMA.solution : OMA.R_oeis_a334086_R1_H2_R1_H1_R1.H1 := liftD
