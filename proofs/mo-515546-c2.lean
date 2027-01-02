import OMAStatements.S_mo_515546_c2
-- Problem: mo-515546-c2
-- Upstream: open-math-agents statements/mo-515546-c2.lean (declaration OMA.S_mo_515546_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Every prime `p` in `(n, 2n]` is at least `n + 1` and divides `C(2n, n)` (`Nat.Prime.dvd_choose`). These are distinct primes, so their product divides the central binomial coefficient, and `(n+1)^#primes ≤ ∏ p ≤ centralBinom n ≤ 4^n` (`Finset.pow_card_le_prod`, `Finset.prod_primes_dvd`, `Nat.centralBinom_le_four_pow`).
-/

namespace OMA.P5155

theorem sol_aux : ∀ n : ℕ,
    (n + 1) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card ≤ 4 ^ n := by
  intro n
  set s := (Finset.Ioc n (2 * n)).filter Nat.Prime with hs
  have h1 : (n + 1) ^ s.card ≤ ∏ p ∈ s, p := by
    apply Finset.pow_card_le_prod
    intro p hp
    rw [hs, Finset.mem_filter, Finset.mem_Ioc] at hp
    omega
  have h2 : ∏ p ∈ s, p ∣ Nat.centralBinom n := by
    apply Finset.prod_primes_dvd
    · intro p hp; exact (Finset.mem_filter.1 hp).2.prime
    · intro p hp
      obtain ⟨hI, hpp⟩ := Finset.mem_filter.1 hp
      obtain ⟨h3, h4⟩ := Finset.mem_Ioc.1 hI
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact hpp.dvd_choose (by omega) (by omega) h4
  have h3 := Nat.le_of_dvd (Nat.centralBinom_pos n) h2
  exact h1.trans (h3.trans (Nat.centralBinom_le_four_pow n))

end OMA.P5155

theorem OMA.solution : type_of% @OMA.S_mo_515546_c2.main := OMA.P5155.sol_aux
