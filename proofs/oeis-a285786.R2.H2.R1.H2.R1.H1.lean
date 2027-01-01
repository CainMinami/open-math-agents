import OMAReductions.R_oeis_a285786_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @eoin-or for the R2 equivalence and the trial division approach.
-- Source: https://oeis.org/A285786
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2edb8b06bafab159910943b68901942cfd3afa14/reductions/oeis-a285786.R2.lean
-- Throughout this interval the first 26 odd numbers above the lower
-- endpoint suffice. Lean finds the offset and checks divisibility itself.

private def nearbyPrime (n : ℕ) : Bool :=
  (List.range 26).any fun j =>
    let p := 2 * (n-1)^2 + (2*j+1)
    (List.range 777).all fun i =>
      let d := 2*i+3
      !Nat.ble (d*d) p || !Nat.beq (p%d) 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem coveredBlock (i : Fin 11) : ∀ j : Fin 25,
    nearbyPrime (551 + 50*i.val + 2*j.val) = true := by
  fin_cases i <;> decide +kernel

private theorem intervalPrime (n : ℕ) (lo : 550 < n) (hi : n ≤ 1100) (odd : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ 2 * (n-1)^2 < p ∧ p ≤ 2*n^2 := by
  obtain ⟨k, hk⟩ := odd
  let i : Fin 11 := ⟨(k-275)/25, by omega⟩
  let j : Fin 25 := ⟨(k-275)%25, by omega⟩
  have h := coveredBlock i j
  rw [show 551 + 50*i.val + 2*j.val = n by dsimp [i,j]; omega,
      nearbyPrime, List.any_eq_true] at h
  obtain ⟨t, ht, test⟩ := h
  have ht' := List.mem_range.mp ht
  let p := 2 * (n-1)^2 + (2*t+1)
  have large : 2 * (n-1)^2 < p := by unfold p; omega
  have le : p ≤ 2 * n^2 := by
    have e : (n-1)^2 + 2*n = n^2 + 1 := by
      cases n with
      | zero => omega
      | succ m => simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
    unfold p
    omega
  refine ⟨p, ?_, large, le⟩
  have hp : 2 ≤ p := by
    have : 1 ≤ (n-1)^2 := Nat.one_le_pow _ _ (by omega)
    omega
  by_contra hnp
  let d := p.minFac
  have primeD : d.Prime := Nat.minFac_prime (by omega : p ≠ 1)
  have d2 : 2 ≤ d := primeD.two_le
  have div : p % d = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd p)
  have dne : d ≠ 2 := by
    intro h2
    rw [h2] at div
    unfold p at div
    omega
  have parity := primeD.mod_two_eq_one_iff_ne_two.mpr dne
  have sq : d * d ≤ p := by
    rw [← pow_two]
    exact Nat.minFac_sq_le_self (by omega) hnp
  have pmax : p ≤ 2420000 := le.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hi 2))
  have small : d < 1557 := by
    by_contra! bad
    have := Nat.mul_le_mul bad bad
    omega
  let r := (d-3)/2
  have idx : 2*r+3 = d := by omega
  have t0 := List.all_eq_true.mp test r (List.mem_range.mpr (by omega))
  change (!Nat.ble ((2*r+3)*(2*r+3)) p || !Nat.beq (p%(2*r+3)) 0) = true at t0
  rw [idx, Nat.ble_eq.mpr sq, Nat.beq_eq.mpr div] at t0
  exact Bool.false_ne_true t0

theorem OMA.solution : OMA.R_oeis_a285786_R2_H2_R1_H2_R1.H1 := by
  intro n lo hi odd _ _
  exact (OMA.R_oeis_a285786_R2.exists_prime_in_interval_iff_dvd_centralBinom
    (n := n) (by omega)).mp (intervalPrime n lo hi odd)
