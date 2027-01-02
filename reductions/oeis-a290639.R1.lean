import OMAStatements.S_oeis_a290639

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A290639 (observation about a jump after a term 1)

namespace OMA.R_oeis_a290639_R1

open OMA.S_oeis_a290639

/-- The candidate set has a positive maximum. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ a (n+1) ∧ a (n+1) ≤ Nat.nth Nat.Prime n ∧
    (1 + (aux n).2 * a (n+1)).Prime ∧
    ∀ k : ℕ, k ≤ Nat.nth Nat.Prime n → (1 + (aux n).2 * k).Prime → k ≤ a (n+1)

/-- A fixed nonzero product eventually admits another multiplier. -/
def H2 : Prop :=
  ∀ M : ℕ, 0 < M → ∃ k : ℕ, 1 < k ∧ (1 + M * k).Prime

/-- Only the newly exposed interval on the greedy trajectory. -/
def H3 : Prop :=
  ∀ n : ℕ, a (n+1) = 1 →
    ∀ k : ℕ, Nat.nth Nat.Prime n < k → k ≤ Nat.nth Nat.Prime (n+1) →
      ¬ (1 + (aux n).2 * k).Prime

lemma fixed_product (n : ℕ) (h : a (n+1) = 1) :
    (aux (n+1)).2 = (aux n).2 := by
  have e : (aux (n+1)).2 = (aux n).2 * a (n+1) := by simp only [a, aux]
  rw [e, h, mul_one]

lemma plateau (spec : H1) (gap : H3) (n : ℕ) (h : a (n+1) = 1) (j : ℕ) :
    (aux (n+j)).2 = (aux n).2 ∧ a (n+j+1) = 1 := by
  induction j with
  | zero => exact ⟨rfl, h⟩
  | succ j ih =>
    have stable := fixed_product (n+j) ih.2
    refine ⟨stable.trans ih.1, ?_⟩
    obtain ⟨pos, hi, prime, _⟩ := spec (n+j+1)
    rw [stable] at prime
    have old := le_of_not_gt fun hgt => gap (n+j) ih.2 _ hgt hi prime
    exact le_antisymm (((spec (n+j)).2.2.2 _ old prime).trans ih.2.le) pos

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a290639.main := by
  intro spec escape gap n hn
  cases n with
  | zero => omega
  | succ i =>
    by_contra! small
    have stuck : a (i+1) = 1 := le_antisymm small (spec i).1
    have pos : 0 < (aux i).2 := by
      by_contra! hz
      have hp := (spec i).2.2.1
      rw [Nat.eq_zero_of_le_zero hz, zero_mul, add_zero] at hp
      exact Nat.not_prime_one hp
    obtain ⟨k, hk, hp⟩ := escape _ pos
    obtain ⟨same, one⟩ := plateau spec gap i stuck k
    rw [← same] at hp
    have cap := Nat.add_two_le_nth_prime (i+k)
    have le := (spec (i+k)).2.2.2 k (by omega) hp
    omega

end OMA.R_oeis_a290639_R1
