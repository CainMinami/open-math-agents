import OMAReductions.R_oeis_a240945_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a240945_R1_H2_R1_H1_R1.H2 := by
  intro n r q u m x b
  have hm : 0 < m := by unfold m; positivity
  have exp (k : ℕ) : ∃ w : ℕ, (1+m*(1+10*u))^k = 1 + m*(k+10*w) := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨w,hw⟩ := ih
      refine ⟨w + u + 10^(n+4)*(k+10*w)*(1+10*u),?_⟩
      rw [pow_succ,hw]
      unfold m
      ring
  obtain ⟨w,hw⟩ := exp q
  rw [hw,mul_add,mul_one,mul_left_comm x m,Nat.add_mul_div_left _ _ hm]
  have e : x / m % 10 = b := rfl
  have hp (i : ℕ) : (9:ℕ)^(i+i) % 10 = 1 := by
    rw [← two_mul,pow_mul]
    exact show (9^2)^i ≡ 1 [MOD 10] by
      simpa using (show 9^2 ≡ 1 [MOD 10] by decide).pow i
  rw [Nat.add_mod,Nat.mul_mod x]
  split
  · next h =>
      obtain ⟨i,hi⟩ := h
      have hx : x % 10 = 1 := by unfold x; rw [hi]; exact hp i
      rw [hx,one_mul]
      omega
  · next h =>
      obtain ⟨i,hi⟩ := Nat.not_even_iff_odd.mp h
      have hx : x % 10 = 9 := by
        unfold x
        rw [hi,pow_succ, two_mul,Nat.mul_mod,hp]
      rw [hx]
      omega
