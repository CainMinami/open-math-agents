import OMAReductions.R_oeis_a177768_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open Nat

private lemma residues (N j x q : ℕ) (hj : j < N) (he : x + 2^j + 1 = 2^N)
    (hq : q.Prime) (h2 : 2 < q) (hd : q ∣ x) :
    let t := orderOf (2 : ZMod q)
    ¬ t ∣ N ∧ ¬ t ∣ (N-j) ∧ (2 : ZMod q)^(N%t) = 2^(j%t) + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hzero := (ZMod.natCast_eq_zero_iff x q).mpr hd
  have hn : (2 : ZMod q) ≠ 0 := by
    have h : ¬ q ∣ 2 := fun h => (Nat.le_of_dvd (by decide) h).not_gt h2
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp h
  have hl := congrArg (Nat.cast : ℕ → ZMod q) he
  push_cast at hl
  rw [hzero,zero_add] at hl
  refine ⟨?_,?_,?_⟩
  · intro hf
    rw [orderOf_dvd_iff_pow_eq_one.mp hf] at hl
    exact pow_ne_zero j hn (add_right_cancel (hl.trans (zero_add _).symm))
  · intro hf
    have hr : (2:ZMod q)^N = 2^j := by
      calc
        _ = (2:ZMod q)^(N-j+j) := by rw [Nat.sub_add_cancel hj.le]
        _ = 2^j := by rw [pow_add,orderOf_dvd_iff_pow_eq_one.mp hf,one_mul]
    rw [hr] at hl
    exact one_ne_zero (add_left_cancel (hl.trans (add_zero _).symm))
  · rw [pow_mod_orderOf,pow_mod_orderOf,hl]

private lemma obstruction (N j x : ℕ) (hN : 3 ≤ N) (hj : 1 ≤ j) (hu : j < N)
    (he : x + 2^j + 1 = 2^N) (hn : ¬ x.Prime) :
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q^2 < 2^N ∧
      let t := orderOf (2 : ZMod q)
      ¬ t ∣ N ∧ ¬ t ∣ (N-j) ∧ (2 : ZMod q)^(N%t) = 2^(j%t) + 1 := by
  have hs : 2^j*2 ≤ 2^N := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hu
  have hl : 2^3 ≤ 2^N := Nat.pow_le_pow_right (by decide : 0 < 2) hN
  have hodd : ¬ 2 ∣ x := by
    have hd := dvd_pow_self 2 (by omega : j ≠ 0)
    have hd' := dvd_pow_self 2 (by omega : N ≠ 0)
    omega
  let q := x.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : x ≠ 1)
  have hd : q ∣ x := Nat.minFac_dvd x
  have h2 : 2 < q := by
    have := hq.two_le
    by_contra! hf
    exact hodd ((show q = 2 by omega) ▸ hd)
  refine ⟨q,hq,h2,?_,residues N j x q hu he hq h2 hd⟩
  exact lt_of_le_of_lt (Nat.minFac_sq_le_self (by omega) hn) (by omega)

theorem OMA.solution : OMA.R_oeis_a177768_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := obstruction
