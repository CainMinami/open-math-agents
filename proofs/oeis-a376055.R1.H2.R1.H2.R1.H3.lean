import OMAReductions.R_oeis_a376055_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a376055_R1_H2_R1_H2_R1.H3 := by
  intro p e d a b hp odd hpa hb lim k hk
  let q := p^min a e
  have qc : q ∣ p^e := pow_dvd_pow _ (min_le_right _ _)
  have qd : q ∣ d := (pow_dvd_pow _ (min_le_left a e)).trans hpa
  have qdv : q ∣ p^e - d%p^e := Nat.dvd_sub qc ((Nat.dvd_mod_iff qc).mpr qd)
  have cp : q.Coprime (2^k) :=
    ((Nat.coprime_two_right.mpr odd).pow_left _).pow_right _
  have pos := pow_pos hp.pos e
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.mod_lt d pos))
    (cp.mul_dvd_of_dvd_of_dvd qdv hk)
  have eq : p^e = q*p^(e-a) := by
    unfold q
    rw [← pow_add,show min a e + (e-a) = e by omega]
  have bnd : 2^k ≤ p^(e-a) := Nat.le_of_mul_le_mul_left
    (le.trans ((Nat.sub_le _ _).trans eq.le)) (pow_pos hp.pos _)
  have hlog : k ≤ Nat.log 2 (p^(e-a)) := by
    by_contra! h
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans bnd)
  have dv := pow_dvd_pow_of_dvd hb 2
  rw [← pow_mul,Nat.mul_comm b] at dv
  exact (pow_dvd_pow 2 (hlog.trans lim)).trans dv

