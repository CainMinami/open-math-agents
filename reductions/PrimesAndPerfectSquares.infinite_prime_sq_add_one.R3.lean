import FormalConjectures.Wikipedia.PrimesAndPerfectSquares
import Mathlib

/-!
Sieve even inputs in a cubic interval. A composite survivor has exactly two
prime factors, counted with multiplicity. Thus a one-sided estimate on the
signed Liouville sum is sufficient together with a lower survivor count.
-/

namespace OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R3

open Finset ArithmeticFunction
open scoped Classical

def H1 : Prop := ∀ k p : ℕ, p.Prime → p ∣ (2*k)^2 + 1 → p % 4 = 1

def H2 : Prop := ∀ m : ℕ, 1 < m → m < m.minFac^3 → ¬ m.Prime → liouville m = 1

def H3 : Prop := ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    N^2 < ((Ioc (N^3) (2*N^3)).filter fun k =>
      ∀ p : ℕ, p.Prime → p % 4 = 1 → p ≤ 3*N^2 → ¬ p ∣ (2*k)^2+1).card

def H4 : Prop := ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    (∑ k ∈ Ioc (N^3) (2*N^3) with
      (∀ p : ℕ, p.Prime → p % 4 = 1 → p ≤ 3*N^2 → ¬ p ∣ (2*k)^2+1),
      liouville ((2*k)^2+1)) ≤ (N:ℤ)^2

theorem main : H1 → H2 → H3 → H4 →
    type_of% @PrimesAndPerfectSquares.infinite_prime_sq_add_one := by
  intro hmod hpar hsize hsign
  obtain ⟨L,hL⟩ := hsign
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨N,hN,hc⟩ := hsize (b+L+1)
  have hp : 1 ≤ N := by omega
  have h3 : N ≤ N^3 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ (3:ℕ) by decide)
  let S := (Ioc (N^3) (2*N^3)).filter fun k =>
    ∀ p : ℕ, p.Prime → p % 4 = 1 → p ≤ 3*N^2 → ¬ p ∣ (2*k)^2+1
  by_contra hnone
  have hone (k : ℕ) (hk : k ∈ S) : liouville ((2*k)^2+1) = 1 := by
    obtain ⟨hi, hdiv⟩ := mem_filter.mp hk
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    let m := (2*k)^2 + 1
    have hm : 1 < m := by
      have hk0 : 0 < k := by omega
      unfold m
      exact Nat.lt_add_of_pos_left (by positivity)
    have hf := Nat.minFac_prime (show m ≠ 1 by omega)
    have hmin : 3*N^2 < m.minFac := lt_of_not_ge fun h =>
      hdiv _ hf (hmod k _ hf (Nat.minFac_dvd m)) h (Nat.minFac_dvd m)
    refine hpar m hm ?_ (fun h => hnone ⟨2*k, Nat.prime_iff.mp h, by omega⟩)
    have hle : m ≤ (2*(2*N^3))^2+1 :=
      Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hu) 2) _
    have h6 : 1 ≤ N^6 := by
      change 0 < N^6
      exact pow_pos (by omega) 6
    exact hle.trans_lt ((show (2*(2*N^3))^2+1 < (3*N^2)^3 by nlinarith).trans_le
      (Nat.pow_le_pow_left hmin.le 3))
  have hs := hL N (by omega)
  change (∑ k ∈ S, liouville ((2*k)^2+1)) ≤ (N:ℤ)^2 at hs
  rw [sum_congr rfl hone, sum_const,nsmul_eq_mul,mul_one] at hs
  change N^2 < S.card at hc
  exact hc.not_ge (by exact_mod_cast hs)

end OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R3
