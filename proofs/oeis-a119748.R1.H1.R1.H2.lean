import OMAReductions.R_oeis_a119748_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

open OMA.R_oeis_a119748_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a119748_R1_H1_R1.H2 := by
  intro m k hk D
  unfold D
  refine ⟨prod_ne_zero_iff.mpr (fun p hp => (mem_filter.mp hp).2.1.ne_zero),?_⟩
  intro v hv
  rw [Nat.coprime_prod_left_iff]
  constructor
  · intro h
    by_contra! fail
    have pr := Nat.minFac_prime (show v ≠ 1 by omega)
    have u := (Nat.le_self_pow hk.ne' v.minFac).trans fail
    have c := h v.minFac (mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,u⟩,pr,fail⟩)
    exact pr.coprime_iff_not_dvd.mp c (Nat.minFac_dvd v)
  · intro high p hp
    obtain ⟨_,pr,b⟩ := mem_filter.mp hp
    apply pr.coprime_iff_not_dvd.mpr
    intro d
    exact high.not_ge ((Nat.pow_le_pow_left (Nat.minFac_le_of_dvd pr.two_le d) k).trans b)
