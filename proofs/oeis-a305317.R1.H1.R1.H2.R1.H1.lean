import OMAReductions.R_oeis_a305317_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a305317_R1_H1_R1_H2_R1.H1 := by
  intro t p a b ht h hle e f
  have d : a^2 = b^2+p := by linarith only [e,f]
  have db : 2*b+1 ≤ p := by nlinarith [Nat.pow_le_pow_left h 2]
  have da : 2*a ≤ p+1 := by
    obtain ⟨z,hz⟩ : ∃ z : ℕ, a = b + 1 + z := ⟨a-(b+1),by omega⟩
    rw [hz] at d ⊢
    nlinarith
  refine ⟨?_,da,db⟩
  have total : a^2+b^2+2*t^2 = 3*t*p := by linarith only [e,f]
  have pt : p ≤ 2*t := by
    by_contra! large
    have tp : 0 < t := by omega
    nlinarith [Nat.pow_le_pow_left hle 2, Nat.mul_lt_mul_of_pos_left large tp]
  have aa := Nat.pow_le_pow_left da 2
  have bb : 4*b^2+2*p ≤ p^2+1 := by
    obtain ⟨z,hz⟩ : ∃ z : ℕ, p = 2*b+1+z := ⟨p-(2*b+1),by omega⟩
    rw [hz]
    nlinarith
  by_contra! large
  have tp : 0 < t := by omega
  nlinarith only [Nat.mul_le_mul_left p pt,Nat.mul_le_mul_left t large,
    tp,aa,bb,total]

