import OMAReductions.R_oeis_a293663_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a293663_R1_H2_R1.H1 := by
  intro p m a b hp hp10 hpm hroot hnd ha hap hb hbp hab
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (p-1) := ⟨by omega⟩
  let R := ∑ i ∈ range m, (10 : ZMod p)^i
  have hr : R ≠ 0 := by
    intro h
    have hg := geom_sum_mul (10 : ZMod p) m
    change R * _ = _ at hg
    rw [h, zero_mul] at hg
    exact hnd ((hroot.pow_eq_one_iff_dvd _).mp (sub_eq_zero.mp hg.symm))
  have hne : (a : ZMod p) ≠ b := by
    intro h
    have he := (ZMod.natCast_eq_natCast_iff' a b p).mp h
    rw [Nat.mod_eq_of_lt hap, Nat.mod_eq_of_lt hbp] at he
    exact hab he
  have ha' : (a : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt ha hap) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hdiff := sub_ne_zero.mpr hne
  let u := (a : ZMod p) * R / (a - (b : ZMod p))
  have hu : u ≠ 0 := div_ne_zero (mul_ne_zero ha' hr) hdiff
  obtain ⟨j, hj, hpow⟩ := hroot.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu)
  have hjm : j < m := by omega
  let v := a * (∑ i ∈ (range m).erase j, 10^i) + b * 10^j
  have he : (10 : ZMod p)^j * (a - (b : ZMod p)) = a * R :=
    (eq_div_iff hdiff).mp hpow
  have hv : p ∣ v := by
    apply (ZMod.natCast_eq_zero_iff v p).mp
    unfold v
    push_cast
    have hsum : ∑ i ∈ (range m).erase j, (10 : ZMod p)^i + 10^j = R :=
      sum_erase_add _ _ (mem_range.mpr hjm)
    rw [← hsum] at he
    linear_combination -he
  have hlarge : p < v := by
    have aux : ∑ i ∈ range m, 10^i ≤ v := by
      rw [← sum_erase_add _ _ (mem_range.mpr hjm)]
      unfold v
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ ha) (Nat.le_mul_of_pos_left _ hb)
    have lower : 10^(m-1) ≤ ∑ i ∈ range m, 10^i :=
      single_le_sum (f := fun i => (10:ℕ)^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    have hpow2 := Nat.lt_two_pow_self (n := m-2)
    have h10 : 2^(m-2) ≤ 10^(m-2) := Nat.pow_le_pow_left (by decide) _
    rw [show m-1 = m-2+1 by omega, pow_succ] at lower
    omega
  refine ⟨j, hjm, fun h => ?_⟩
  rcases (Nat.dvd_prime h).mp hv with h | h <;> omega
