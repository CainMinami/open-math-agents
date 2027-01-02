import OMAReductions.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! A prime endpoint survives both parts of the divisor sieve. -/

open Finset

theorem small (n : ℕ) (hn : 8000000000000002000 < n) : (Nat.log 2 n + 1)^2 ≤ n := by
  have aux (i : ℕ) (hi : 6 ≤ i) : (i+1)^2 ≤ 2^i := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [pow_succ 2]
      nlinarith
  have hlo : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
  exact (aux _ hlo).trans (Nat.pow_log_le_self _ (by omega))

theorem OMA.solution : OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n d hn hl hu hp S V
  have hd := hu.trans_le (small n hn)
  have hx : n < n^2+d := by nlinarith
  refine ⟨hd.le,mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,le_rfl⟩,
    hp.coprime_factorial_of_lt (hd.trans hx)⟩,?_⟩
  intro hv
  obtain ⟨q,hq,he⟩ := mem_image.mp hv
  obtain ⟨hi,hprime⟩ := mem_filter.mp hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have hm := Nat.mod_lt (n^2) (by omega : 0 < q)
  have hv : q ∣ n^2+d := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : d < q),
      show n^2%q+d = q by omega, Nat.mod_self]
  have := (Nat.dvd_prime hp).mp hv
  have := hprime.two_le
  omega
