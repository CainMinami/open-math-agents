import OMAReductions.R_oeis_a338790_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Compute the divisor sum by the geometric sums at the distinct
prime factors. The inequality holds for all multiples of four here. -/

open OMA.S_oeis_a338790 (rad)
open ArithmeticFunction

private def geomProduct (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p^i

private lemma geom_eq {n : ℕ} (hn : n ≠ 0) : sigma 1 n = geomProduct n := by
  rw [OMA.R_oeis_a338790_R1.sigma_prod hn]
  apply Finset.prod_congr rfl
  intro p hp
  exact sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private lemma band : ∀ i : Fin 150, let n := 4 * (i.val + 151);
    rad n ^ 2 ≠ geomProduct n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a338790_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hd _ _
  obtain ⟨m, rfl⟩ := hd
  rw [geom_eq (by omega)]
  have h := band ⟨m-151, by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 151 ≤ m)] at h
  exact h
