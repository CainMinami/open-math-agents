import OMAReductions.R_oeis_a111677_R1_H1_R1

/-!
Structural split of `oeis-a111677.R1.H1.R1.H1` on the first two lifts `m + j * q`, `j ∈ {1, 2}`.

`H1` is the case where `m + q` or `m + 2q` is prime (`q = 10^(number of digits of m)`); since
`m < q` that prime is `≡ m (mod q)`, and `m + 2q < 3q ≤ m q`. It is proved below as `H1_holds`.
`H2` is the open remainder, where both lifts are composite.
-/

namespace OMA.R_oeis_a111677_R1_H1_R1_H1_R1

private theorem lift (m q j : ℕ) (hm : 3 ≤ m) (hq : m < q) (hj : j ≤ 2)
    (hp : (m + j * q).Prime) : ∃ p : ℕ, p.Prime ∧ p % q = m ∧ p < m * q := by
  refine ⟨m + j * q, hp, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  · have h1 : j * q ≤ 2 * q := Nat.mul_le_mul_right q hj
    have h2 : 3 * q ≤ m * q := Nat.mul_le_mul_right q hm
    omega

def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → (m % 10 = 1 ∨ m % 10 = 9) → ¬ m.Prime →
    let q := 10 ^ (Nat.digits 10 m).length
    ((m + q).Prime ∨ (m + 2 * q).Prime) →
    ∃ p : ℕ, p.Prime ∧ p % q = m ∧ p < m * q

def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → (m % 10 = 1 ∨ m % 10 = 9) → ¬ m.Prime →
    let q := 10 ^ (Nat.digits 10 m).length
    ¬ (m + q).Prime → ¬ (m + 2 * q).Prime →
    ∃ p : ℕ, p.Prime ∧ p % q = m ∧ p < m * q

theorem H1_holds : H1 := by
  intro m hm _ _ q h
  have hq : m < q := Nat.lt_base_pow_length_digits (by norm_num)
  rcases h with h | h
  · exact lift m q 1 hm hq (by norm_num) (by simpa using h)
  · exact lift m q 2 hm hq (by norm_num) h

theorem main : H1 → H2 → OMA.R_oeis_a111677_R1_H1_R1.H1 := by
  intro h1 h2 m hm hd hp
  by_cases a : (m + 10 ^ (Nat.digits 10 m).length).Prime
  · exact h1 m hm hd hp (Or.inl a)
  by_cases b : (m + 2 * 10 ^ (Nat.digits 10 m).length).Prime
  · exact h1 m hm hd hp (Or.inr b)
  exact h2 m hm hd hp a b

end OMA.R_oeis_a111677_R1_H1_R1_H1_R1
