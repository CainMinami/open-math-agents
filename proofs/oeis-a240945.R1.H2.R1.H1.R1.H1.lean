import OMAReductions.R_oeis_a240945_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a240945_R1_H2_R1_H1_R1.H1 := by
  have exp (a t q : ℕ) : ∃ w : ℕ, (1+a*t)^q = 1 + q*a*t + a^2*w := by
    induction q with
    | zero => exact ⟨0,by simp⟩
    | succ q ih =>
      obtain ⟨w,hw⟩ := ih
      refine ⟨w + q*t^2 + a*t*w,?_⟩
      rw [pow_succ,hw]
      ring
  intro n
  induction n with
  | zero =>
    refine ⟨9^2500 / 1000000,?_⟩
    have h : (9:ℕ)^2500 % 1000000 = 100001 := by decide +kernel
    have e := Nat.mod_add_div (9^2500) 1000000
    rw [h] at e
    rw [pow_zero,mul_one]
    omega
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨w,hw⟩ := exp (10^(n+5)) (1+10*u) 10
    refine ⟨u + 10^(n+3)*w,?_⟩
    rw [pow_succ (10:ℕ) n,← mul_assoc,pow_mul,hu,hw]
    ring
