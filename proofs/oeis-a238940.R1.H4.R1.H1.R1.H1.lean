import OMAReductions.R_oeis_a238940_R1_H4_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a238940_R1_H4_R1_H1_R1.H1 := by
  intro k i hik hsize hz
  let x := 4^k
  let b := (x / 100^i) % 100
  have digit (j : ℕ) (hj : j < 2*(i+1)) : x / 10^j % 10 ≠ 0 := by
    intro h
    by_cases hle : 10^(j+1) ≤ x
    · exact hz (OMA.R_oeis_a238940_R1_H4_R1.digit_mem j x hle h)
    have hjx : 10^j ≤ x := by
      calc
        10^j ≤ 10^(2*i+1) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 10*100^i := by rw [pow_succ',pow_mul]; rfl
        _ ≤ x := hsize
    have hlt : x / 10^j < 10 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [pow_succ'] at hle
      omega
    rw [Nat.mod_eq_of_lt hlt] at h
    have := Nat.div_pos hjx (by positivity)
    omega
  have hlo : b % 10 ≠ 0 := by
    unfold b
    rw [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100),show (100:ℕ) = 10^2 by norm_num,← pow_mul]
    exact digit _ (by omega)
  have hhi : b / 10 ≠ 0 := by
    have h := digit (2*i+1) (by omega)
    rw [pow_succ,pow_mul,← Nat.div_div_eq_div_mul,← Nat.mod_mul_right_div_self] at h
    exact h
  refine ⟨b,by omega,Nat.mod_lt _ (by decide),hlo,?_⟩
  have split (j : ℕ) (hj : j ≤ k) : x % 100^j = 4^j * (4^(k-j) % 25^j) := by
    rw [← Nat.mul_mod_mul_left,← mul_pow,← pow_add,Nat.add_sub_of_le hj]
    rfl
  have h : x % 100^(i+1) = x % 100^i + b * 100^i := by
    have h1 := Nat.mod_add_div (x % (100^i * 100)) (100^i)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mul_right_div_self] at h1
    rw [pow_succ,mul_comm b]
    exact h1.symm
  rw [split (i+1) hik,split i hik.le,pow_succ,show (100:ℕ)^i = 4^i*25^i by rw [← mul_pow]; rfl] at h
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (4:ℕ)^i)
  rw [← mul_assoc,h]
  ring
