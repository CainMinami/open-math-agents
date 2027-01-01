import OMAReductions.R_oeis_a083462_R2_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a083462_R2_H1_R1_H2_R1.H1 := by
  intro e o d he ho hd
  have compare (a c : ℕ) (h1 : a=3*c) (h2 : 10*c ≤ e) : 10^a ≤ 2^e := by
    rw [h1,pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 10^3 ≤ 2^10) c).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) h2)
  have small := compare 300 100 rfl he
  have big : 2048 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ e)
  have upper : o+2^e < 10^(d+d) :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp hd.le
  have dl : 151 ≤ d := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : d+d ≤ 300)
    omega
  have lower : 10^(d+d-1) ≤ o+2^e :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mp (by omega)
  have de : d ≤ e := by
    by_contra! bad
    have t : 2^(e+1) ≤ 10^(d+d-1) :=
      (Nat.pow_le_pow_left (by decide : 2 ≤ 10) _).trans
        (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
    rw [pow_succ] at t
    omega
  have low : e ≤ Nat.log 2 (10^(d+d)) :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  have up : Nat.log 2 (10^(d+d)) < e+4 := by
    apply Nat.log_lt_of_lt_pow (by positivity)
    rw [show d+d = d+d-1+1 by omega,pow_succ,pow_add (2:ℕ)]
    norm_num
    omega
  exact ⟨dl,de,Nat.log 2 (10^(d+d))-e,by omega, Nat.add_sub_of_le low⟩

