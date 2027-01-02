import OMAReductions.R_OeisA238585_conjecture_2_R1_H2_R1_H2_R1
import Mathlib

/-! Prime index conversion and a lower-bound sieve for a sum of two squares. -/

open Finset

private theorem sieveD (x q : ℕ) (hx : 10 ≤ x) (he : Even x)
    (hlo : 11 ≤ q) (hle : q ≤ x) (hp : q.Prime) (hc : ¬ q ∣ x) :
    (q^2+x^2).Prime ↔
      ∀ r : ℕ, r.Prime → r^2 ≤ 2*x^2 → r%4=1 → ¬ r ∣ x → ¬ r ∣ q^2+x^2 := by
  have hx2 : 2 < x^2 := by nlinarith
  have hN : 1 < q^2+x^2 := by omega
  constructor
  · intro h r hr hle' _ _ hd
    rcases h.eq_one_or_self_of_dvd r hd with ha | ha
    · exact hr.ne_one ha
    · have hl : x^2 ≤ r := by omega
      nlinarith
  intro h
  by_contra hn
  let r := (q^2+x^2).minFac
  have hr : r.Prime := Nat.minFac_prime hN.ne'
  have hr2 : r^2 ≤ 2*x^2 :=
    (Nat.minFac_sq_le_self (by omega) hn).trans (by nlinarith [Nat.pow_le_pow_left hle 2])
  have hd : r ∣ q^2+x^2 := Nat.minFac_dvd _
  have hnx : ¬ r ∣ x := by
    intro hdx
    have hdq := hr.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow hdx (by decide : 2 ≠ 0))).mp hd)
    have hq := (Nat.dvd_prime hp).mp hdq
    exact hc ((hq.resolve_left hr.ne_one) ▸ hdx)
  have hrne : r ≠ 2 := fun hh => hnx (hh.symm ▸ even_iff_two_dvd.mp he)
  have hodd := hr.eq_two_or_odd.resolve_left hrne
  have _ : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow] at hz
  have hx0 : (x:ZMod r) ≠ 0 := mt (ZMod.natCast_eq_zero_iff x r).mp hnx
  have hn3 := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hx0 (eq_neg_of_add_eq_zero_left hz)
  exact h r hr hr2 (by omega) hnx hd

theorem OMA.solution : OMA.R_OeisA238585_conjecture_2_R1_H2_R1_H2_R1.H2 := sieveD
