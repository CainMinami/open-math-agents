import OMAStatements.S_oeis_a215461_c2
-- Problem: oeis-a215461-c2
-- Upstream: open-math-agents statements/oeis-a215461-c2.lean (declaration OMA.S_oeis_a215461_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Split on `n % 3`. If `n ≡ 0`, take `p = 3`, `q = 2n - 3`; if `n ≡ 1`, `p = 5`, `q = 2n - 5`; if `n ≡ 2`, `p = 7`, `q = 2n - 7`. In each case `q` is odd, divisible by 3 and at least 9 (as `n ≥ 6`, and `n ≥ 7`, `n ≥ 8` in the last two cases), so 3 is a proper divisor and `q` is not prime. Primality of 3, 5, 7 is checked by bounding divisors (`Nat.le_of_dvd`) and deciding each case.
-/

namespace OMA.PA215461
open OMA.S_oeis_a215461_c2

theorem sol_aux : ∀ n : Nat, 5 < n →
    ∃ p q : Nat, (p = 3 ∨ p = 5 ∨ p = 7) ∧ p % 2 = 1 ∧ q % 2 = 1 ∧
      prime p ∧ ¬prime q ∧ 3 ∣ q ∧ 9 ≤ q ∧ p+q = 2*n := by
  have hp : ∀ p, p = 3 ∨ p = 5 ∨ p = 7 → prime p := by
    rintro p (rfl | rfl | rfl) <;> refine ⟨by decide, fun d hd => ?_⟩ <;>
      have hle := Nat.le_of_dvd (by decide) hd <;>
      (have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega) <;>
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | (left; rfl) | (right; rfl) | (exfalso; revert hd; decide)
  have hq : ∀ q, 3 ∣ q → 9 ≤ q → ¬ prime q := by
    intro q h3 h9 ⟨_, h⟩
    rcases h 3 h3 with h | h <;> omega
  intro n hn
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h | h | h
  · exact ⟨3, 2*n-3, by omega, by omega, by omega, hp 3 (by omega),
      hq _ (by omega) (by omega), by omega, by omega, by omega⟩
  · exact ⟨5, 2*n-5, by omega, by omega, by omega, hp 5 (by omega),
      hq _ (by omega) (by omega), by omega, by omega, by omega⟩
  · exact ⟨7, 2*n-7, by omega, by omega, by omega, hp 7 (by omega),
      hq _ (by omega) (by omega), by omega, by omega, by omega⟩

end OMA.PA215461

theorem OMA.solution : type_of% @OMA.S_oeis_a215461_c2.main := OMA.PA215461.sol_aux
