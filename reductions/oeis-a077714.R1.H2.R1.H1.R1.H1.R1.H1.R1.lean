import OMAReductions.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1

/-!
A failed search at any index sends the very next term to zero. From
there the terms alternate between zero and two forever. Thus one odd
observation after the window certifies every search in the window,
without having to select a witness independently at each index.
-/

namespace OMA.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a077714

def H1 : Prop :=
  ∀ x : ℕ, nextPrimePrefix x ≠ 0 ↔
    ∃ d k : ℕ, 1 ≤ d ∧ d ≤ 9 ∧ (Nat.digits 10 x).length ≤ k ∧ (d * 10^k + x).Prime

def H2 : Prop :=
  nextPrimePrefix 0 = 2 ∧ nextPrimePrefix 2 = 0

def H3 : Prop :=
  ∀ (f : ℕ → ℕ) (y : ℕ), f 0 = 2 → f 2 = 0 →
    ∀ i : ℕ, f^[i] y = 0 → ∀ j ≥ i, f^[j] y = 2*((j-i)%2)

def H4 : Prop :=
  ∃ N : ℕ, 176 ≤ N ∧ Odd (a N)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro search ⟨zero,two⟩ cycle ⟨N,hN,odd⟩ n _ hn
  apply (search (a n)).mp
  intro fail
  have hit : nextPrimePrefix^[n+1] 1 = 0 := by
    rw [Function.iterate_succ_apply']
    exact fail
  have ht : a N = 2*((N-(n+1))%2) := cycle nextPrimePrefix 1 zero two _ hit N (by omega)
  obtain ⟨k,hk⟩ := odd
  omega

end OMA.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1
