import OMAStatements.S_oeis_a187467_c2
import Mathlib

open OMA.S_oeis_a187467_c2

private theorem prime_iff_nat (p : Nat) : prime p ↔ Nat.Prime p := by
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun d hd hdp => ?_⟩
    by_contra hn
    have hd0 : d ≠ 0 := by
      intro hz
      subst d
      simp_all
    exact h ⟨d, hd⟩ (by change 2 ≤ d; omega) (Nat.mod_eq_zero_of_dvd hdp)
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun d hd hm => ?_⟩
    have he := h d.val d.isLt (Nat.dvd_of_mod_eq_zero hm)
    omega

private theorem period (d k t : Nat) (hd : 1 < d) (hk : k * t = 1580)
    (h : 2^k % d = 1) : 2^1580 % d = 1 := by
  have hm : Nat.ModEq d (2^k) 1 := h.trans (Nat.mod_eq_of_lt hd).symm
  have hp := hm.pow t
  change ((2^k)^t) % d = 1^t % d at hp
  rw [← pow_mul, hk, one_pow, Nat.mod_eq_of_lt hd] at hp
  exact hp

private theorem exclude (m p d : Nat) (hd : 2 ≤ d)
    (hlt : d < p * 2^13 - 1) (hstep : 2^1580 % d = 1)
    (hbase : (p * 2^13) % d = 1) :
    ¬ prime (p * 2^(13+1580*m) - 1) := by
  have hpow : (2^(1580*m) : Nat) % d = 1 := by
    induction m with
    | zero => exact Nat.mod_eq_of_lt (by omega)
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih, hstep]
      exact Nat.mod_eq_of_lt (by omega)
  rw [pow_add, ← Nat.mul_assoc]
  let x := p * 2^13 * 2^(1580*m)
  change ¬ prime (x - 1)
  have hx : x % d = 1 := by
    change (p * 2^13 * 2^(1580*m)) % d = 1
    rw [Nat.mul_mod, hbase, hpow]
    exact Nat.mod_eq_of_lt (by omega)
  have hle : p * 2^13 ≤ x :=
    Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
  have he : x - 1 = d * (x / d) := by
    have h := Nat.mod_add_div x d
    omega
  intro h
  apply h.2 ⟨d, by omega⟩ hd
  change (x - 1) % d = 0
  rw [he]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_right d _)

theorem OMA.solution : type_of% @OMA.S_oeis_a187467_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m p ⟨hp, hprime, hw⟩
    by_contra! hlt
    rw [prime_iff_nat] at hprime
    interval_cases p <;> first
      | exact exclude m 3 5 (by decide) (by decide) (period 5 4 395 (by decide) (by decide) (by norm_num)) (by decide) hw
      | exact exclude m 5 3 (by decide) (by decide) (period 3 2 790 (by decide) (by decide) (by norm_num)) (by decide) hw
      | exact exclude m 7 11 (by decide) (by decide) (period 11 10 158 (by decide) (by decide) (by norm_num)) (by decide) hw
      | exact exclude m 11 3 (by decide) (by decide) (period 3 2 790 (by decide) (by decide) (by norm_num)) (by decide) hw
      | exact exclude m 13 5 (by decide) (by decide) (period 5 4 395 (by decide) (by decide) (by norm_num)) (by decide) hw
      | exact exclude m 17 3 (by decide) (by decide) (period 3 2 790 (by decide) (by decide) (by norm_num)) (by decide) hw
      | exact exclude m 19 317 (by decide) (by decide) (period 317 316 5 (by decide) (by decide) (by decide)) (by decide) hw
      | exact exclude m 23 3 (by decide) (by decide) (period 3 2 790 (by decide) (by decide) (by norm_num)) (by decide) hw
      | exact exclude m 29 3 (by decide) (by decide) (period 3 2 790 (by decide) (by decide) (by norm_num)) (by decide) hw
      | norm_num at hprime
  · refine ⟨by decide, (prime_iff_nat _).2 ?_, (prime_iff_nat _).2 ?_⟩ <;> norm_num
  · decide
