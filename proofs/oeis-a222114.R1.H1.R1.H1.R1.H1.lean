import OMAReductions.R_oeis_a222114_R1_H1_R1_H1_R1
import Mathlib
open OMA.S_oeis_a222114 OMA.R_oeis_a222114_R1 Finset

namespace Fold222114

theorem factor {q a b : ℕ} (hq : Odd q) (ha : 1 ≤ a) (hab : a ≤ b)
    (e : min ((a+q/2)%q) (q-(a+q/2)%q) = min ((b+q/2)%q) (q-(b+q/2)%q)) :
    q ∣ (b-a)*(a+b-1) := by
  have ep := Nat.odd_iff.mp hq
  have h := Nat.mod_lt (a+q/2) (show 0 < q by omega)
  have h' := Nat.mod_lt (b+q/2) (show 0 < q by omega)
  have r : (a+q/2)%q = (b+q/2)%q ∨ (a+q/2)%q+(b+q/2)%q = q := by omega
  rcases r with r|r
  · apply dvd_mul_of_dvd_left
    have eq := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr r
    rw [Nat.cast_add,Nat.cast_add] at eq
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_sub hab, sub_eq_zero]
      exact (add_right_cancel eq).symm)
  · apply dvd_mul_of_dvd_right
    have hz := congrArg (fun k : ℕ => (k : ZMod q)) r
    simp only [Nat.cast_add,ZMod.natCast_mod,ZMod.natCast_self] at hz
    have hq' : q/2+q/2+1 = q := by omega
    have z := congrArg (fun k : ℕ => (k : ZMod q)) hq'
    simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_self] at z
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (by omega : 1 ≤ a+b),Nat.cast_add,Nat.cast_one]
    linear_combination hz - z

end Fold222114

open Fold222114 in
theorem OMA.solution : OMA.R_oeis_a222114_R1_H1_R1_H1_R1.H1 := by
  intro n m hm s ho hd
  let f (i : ℕ) (q : ℕ) (_ : q ∈ s) := min ((pr i+q/2)%q) (q-(pr i+q/2)%q)
  let T (q : ℕ) := range (q/2+1)
  have maps : Set.MapsTo f (Icc 1 n : Finset ℕ) (s.pi T : Finset ((q : ℕ) → q ∈ s → ℕ)) := by
    intro i _
    apply mem_pi.mpr
    intro q hq
    apply mem_range.mpr
    have hp := Nat.odd_iff.mp (ho q hq)
    have := Nat.mod_lt (pr i+q/2) (show 0 < q by omega)
    unfold f
    omega
  have ordered {i j : ℕ} (hij : i < j) (hi : i ∈ Icc 1 n) (hj : j ∈ Icc 1 n)
      (he : f i = f j) : False := by
    have hlt := pr_lt (mem_Icc.mp hi).1 hij
    have h : s.lcm id ∣ (pr j-pr i)*(pr i+pr j-1) := by
      refine lcm_dvd fun q hq => ?_
      exact factor (ho q hq) (pr_prime i).pos hlt.le (congrFun (congrFun he q) hq)
    have d := hd.trans (mul_dvd_mul (dvd_refl 6) h)
    rw [← mul_assoc] at d
    obtain ⟨t,ht⟩ := d
    have e : 6*pr i*(pr i-1)%m = 6*pr j*(pr j-1)%m := by
      rw [key_identity _ _ (pr_prime i).pos hlt.le,ht,Nat.add_mul_mod_self_left]
    exact hij.ne (hm.2 (mem_Icc.mp hi) (mem_Icc.mp hj) e)
  have inj : Set.InjOn f (Icc 1 n : Finset ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (ordered h hi hj he).elim
    · exact h
    · exact (ordered h hj hi he.symm).elim
  simpa [T,Nat.card_Icc] using card_le_card_of_injOn f maps inj
