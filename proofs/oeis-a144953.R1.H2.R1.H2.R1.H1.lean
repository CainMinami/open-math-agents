import OMAReductions.R_oeis_a144953_R1_H2_R1_H2_R1
import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a144953_R1_H2_R1_H2_R1.H1 := by
  intro k n hn he hnp hw
  obtain ⟨p,e,hp,ep,eq⟩ := (isPrimePow_nat_iff _).mp hw
  have npos : 1 ≤ n := by omega
  have size : n^3+2 < 2^(12*k) := by
    calc
      _ < (n+1)^3 := by nlinarith [Nat.zero_le (n^2)]
      _ ≤ (2^(4*k))^3 := Nat.pow_le_pow_left hn 3
      _ = _ := by rw [← pow_mul,show 4*k*3 = 12*k by omega]
  have ns (a : ℕ) : a^2 ≠ n^3+2 := by
    intro h
    have b : (n^3+2)%8 = 5 := by
      rw [Nat.add_mod,Nat.pow_mod,show n%8=3 by omega]
    have hx : ∀ t : Fin 8, (t.val^2)%8 ≠ 5 := by decide
    apply hx ⟨a%8,Nat.mod_lt _ (by decide)⟩
    change (a%8)^2%8 = 5
    rwa [← Nat.pow_mod,h]
  have nc (a : ℕ) : a^3 ≠ n^3+2 := by
    intro h
    have b : (n^3+2)%9 = 2 := by
      rw [Nat.add_mod,Nat.pow_mod,show n%9=3 by omega]
    have hx : ∀ t : Fin 9, (t.val^3)%9 ≠ 2 := by decide
    apply hx ⟨a%9,Nat.mod_lt _ (by decide)⟩
    change (a%9)^3%9 = 2
    rwa [← Nat.pow_mod,h]
  have big : 5 ≤ e := by
    by_contra! lt
    interval_cases e
    · exact hnp (by rwa [← eq,pow_one])
    · exact ns p eq
    · exact nc p eq
    · exact ns (p^2) (by rw [← pow_mul]; exact eq)
  have ub : e < 12*k := by
    by_contra! le
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans (Nat.pow_le_pow_left hp.two_le e)
    omega
  have sm : p < 2^(3*k) := by
    by_contra! le
    have h := (Nat.pow_le_pow_left le 4).trans
      (Nat.pow_le_pow_right hp.pos (by omega : 4 ≤ e))
    rw [← pow_mul,show 3*k*4 = 12*k by omega, eq] at h
    omega
  exact ⟨size,⟨p,e⟩,mem_product.mpr ⟨mem_range.mpr sm,mem_range.mpr ub⟩,eq⟩
