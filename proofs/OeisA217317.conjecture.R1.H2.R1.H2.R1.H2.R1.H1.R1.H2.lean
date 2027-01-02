import OMAReductions.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Locate the preceding prime and recover the base of the square. -/

theorem OMA.solution : OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n d hn hu hd hp hnone
  have hl : Nat.log 2 n ≤ 62 := (Nat.log_mono_right hu).trans
    (by decide : Nat.log 2 8000000000000002000 ≤ 62)
  have hd' : d < 3969 := hd.trans_le (Nat.pow_le_pow_left (by omega : Nat.log 2 n+1 ≤ 63) 2)
  have hr : 0 < Nat.count Nat.Prime (n^2+d) := by
    by_contra! he
    have hz := (Nat.count_eq_zero (p:=Nat.Prime) ⟨2, Nat.prime_two⟩).mp (by omega : Nat.count Nat.Prime (n^2+d) = 0)
    rw [Nat.nth_prime_zero_eq_two] at hz
    nlinarith
  let i := Nat.count Nat.Prime (n^2+d)-1
  have he : i+1 = Nat.count Nat.Prime (n^2+d) := by omega
  have hq : Nat.nth Nat.Prime (i+1) = n^2+d := by rw [he, Nat.nth_count hp]
  refine ⟨i,hq,?_,?_,hd'⟩
  · have hs : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    by_contra! hh
    apply hnone
    refine ⟨Nat.nth Nat.Prime i-n^2, by omega, by omega, ?_⟩
    rw [Nat.add_sub_of_le hh.le]
    exact Nat.prime_nth_prime _
  · apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply Nat.sqrt_lt.mpr
      nlinarith
    · exact Nat.le_sqrt.mpr (by rw [← pow_two]; omega)
