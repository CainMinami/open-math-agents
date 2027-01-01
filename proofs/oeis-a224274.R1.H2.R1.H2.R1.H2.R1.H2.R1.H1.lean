import OMAReductions.R_oeis_a224274_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Exact verification of both implications of A224274 up to 604.
Computing the factorial quotient avoids expanding Pascal's recursion.
Credit: @niclorusso for the statement. -/

namespace BinomialFourth
open OMA.S_oeis_a224274

private def quotient (n : ℕ) :=
  (4*n).factorial / (n.factorial * (3*n).factorial) / 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem check : ∀ i : Fin 603, let n := i.val + 2
    quotient n % (n^3) = 1 ↔ n.Prime ∧ n % 2 = 1 := by
  decide +kernel

theorem bounded (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 604) :
    a n ≡ 1 [MOD n^3] ↔ n.Prime ∧ Odd n := by
  have t := check ⟨n-2, by omega⟩
  change quotient (n-2+2) % ((n-2+2)^3) = 1 ↔ _ at t
  have e : a n = quotient n := by
    rw [a, Nat.choose_eq_factorial_div_factorial (by omega), show 4*n-n=3*n by omega]
    rfl
  have h : 1 < n^3 := one_lt_pow₀ (by omega) (by decide)
  rw [Nat.ModEq, e, Nat.mod_eq_of_lt h, Nat.odd_iff]
  simpa only [Nat.sub_add_cancel lo] using t

end BinomialFourth

theorem OMA.solution : OMA.R_oeis_a224274_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ composite _ _ h
  exact composite ((BinomialFourth.bounded n (by omega) hi).mp h).1
