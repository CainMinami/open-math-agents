import OMAReductions.R_oeis_a246907_R1_H2_R1_H3_R1_H2_R2
import Mathlib

open ArithmeticFunction Finset

namespace EvB2

lemma lowerM (m A v S : ℕ) (hA : 2 ≤ A) (hS : v < S)
    (hm : m = A*v+(2*A-1)*S) (he : sigma 1 m = 3*A*v)
    (q : ℕ) (hq : 1 < q) (hd : q ∣ m) : 3*A ≤ q := by
  have m0 : 0 < m := by
    have : 0 < (2*A-1)*S := by apply Nat.mul_pos <;> omega
    omega
  obtain ⟨b,hb⟩ := hd
  have b0 : 0 < b := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hb; omega)
  have lb : b < m := by nlinarith
  have pair := OMA.R_oeis_a246907_R1_H2_R1.sum_le_sigma (n:=m) m0.ne' {m,b} (by
    intro d hd'
    simp only [mem_insert,mem_singleton] at hd'
    rcases hd' with rfl|rfl
    · exact dvd_refl _
    · exact ⟨q,hb.trans (mul_comm _ _)⟩)
  rw [sum_pair lb.ne'] at pair
  have lt : (2*A-1)*v < (2*A-1)*S := Nat.mul_lt_mul_of_pos_left hS (by omega)
  have eq : 2*A-1+1=2*A := by omega
  have bv : b < v := by nlinarith [congrArg (· * v) eq]
  by_contra! h
  nlinarith [Nat.mul_le_mul (show q+1 ≤ 3*A from h) bv.le]

lemma pack (m A v S q t y : ℕ) (hA : 2 ≤ A) (hS : v < S)
    (hm : m = A*v+(2*A-1)*S) (he : sigma 1 m = 3*A*v)
    (hq : q.Prime) (mt : m = q*t) (ty : t ≤ y) (eq : (q+1)*y = 3*A*v) :
    let D := 3*A*v - m
    0 < y ∧ y < v ∧ 3*A ≤ q ∧ (t = 1 ∨ 3*A ≤ t) ∧
      y ≤ D ∧ q ∣ D-y ∧ (D-y)/q + t = y ∧ 3*A*((D-y)/q) < y := by
  intro D
  have m0 : 0 < m := by
    have : 0 < (2*A-1)*S := by apply Nat.mul_pos <;> omega
    omega
  have t0 : 0 < t := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at mt; omega)
  have hq' := lowerM m A v S hA hS hm he q hq.one_lt ⟨t,mt⟩
  have ht : t = 1 ∨ 3*A ≤ t := by
    by_cases e : t = 1
    · exact .inl e
    · exact .inr (lowerM m A v S hA hS hm he t (by omega) ⟨q,mt.trans (mul_comm _ _)⟩)
  let r := y-t
  have ry : r+t=y := Nat.sub_add_cancel ty
  have eD : D = q*r+y := by
    have eq' : 3*A*v = m + (q*r+y) := by nlinarith [congrArg (q*·) ry]
    unfold D
    omega
  have ltD : D < v := by
    have lt : (2*A-1)*v < (2*A-1)*S := Nat.mul_lt_mul_of_pos_left hS (by omega)
    have e : 2*A-1+1=2*A := by omega
    nlinarith [congrArg (· * v) e]
  have hdiv : D-y = q*r := by omega
  refine ⟨by omega,by omega,hq',ht,by omega,⟨r,hdiv⟩,?_,?_⟩
  · rw [hdiv,Nat.mul_div_cancel_left _ hq.pos,ry]
  rw [hdiv,Nat.mul_div_cancel_left _ hq.pos]
  by_contra! le
  have he' : 3*A*D < 3*A*v := Nat.mul_lt_mul_of_pos_left ltD (by omega)
  have hge : (q+1)*y ≤ 3*A*D := calc
    _ = q*y+y := by ring
    _ ≤ q*(3*A*r)+(3*A)*y := Nat.add_le_add (Nat.mul_le_mul_left _ le)
      (Nat.le_mul_of_pos_left _ (by omega))
    _ = _ := by rw [eD]; ring
  omega

end EvB2

theorem OMA.solution : OMA.R_oeis_a246907_R1_H2_R1_H3_R1_H2_R2.H2 :=
  EvB2.pack

