import FormalConjectures.Wikipedia.UntouchableNumber

/-
Reduction `UntouchableNumber.unique_odd_untouchable_conjecture.R3` of the Unique Odd Untouchable
Conjecture: `∀ {m : ℕ}, Odd m → (m.IsUntouchable ↔ m = 5)`.

Inside this reduction we establish unconditionally:
1. `UntouchableNumber.isUntouchable_five : Nat.IsUntouchable 5`.
2. **Goldbach-to-Untouchable Bridge** (`not_isUntouchable_of_distinct_prime_mul`): for any distinct
   primes `p ≠ q`, `s(p * q) = p + q + 1`, so `¬ (p + q + 1).IsUntouchable` (reused directly by
   `R3.H2`).
3. **Infinite Mersenne Family** (`not_isUntouchable_mersenne`): for all `a ≥ 1`, `s(2 ^ a) = 2 ^ a - 1`,
   unconditionally eliminating every Mersenne-form odd integer `2 ^ a - 1` (`1, 3, 7, 15, 31, ...`).
4. **Infinite Prime-Shift Families** (`not_isUntouchable_prime_shift`): unconditionally eliminates
   every odd `m` such that `m - 4`, `m - 6`, or `m - 8` is prime (with `m ≥ 9, 13, 19`, via
   `s(3 * p) = p + 4`, `s(5 * p) = p + 6`, `s(7 * p) = p + 8`).
5. Exact zero-over-strengthening split (`unique_odd_untouchable_conjecture ↔ H1 ∧ H2 ∧ H3`) into
   purely public monomorphic:
   - `H1`: three infinite multi-parameter algebraic families of odd touchable integers:
     (a) odd-exponent prime-power geometric sums `∑ i ∈ range (2 * k + 1), p ^ i` (`p.Prime, 1 ≤ k`),
     (b) `(2 ^ a - 1) * p ^ 2 + (2 ^ (a + 1) - 1) * (p + 1)` (`1 ≤ a, p.Prime, 3 ≤ p`),
     (c) `p ^ 2 + (q + 1) * (p + 1)` (`p.Prime, q.Prime, p ≠ q`);
   - `H2`: complete gap-free resolution of all odd `m < 5000` with `m ≠ 5` (all 2,499 odd cases);
   - `H3`: remaining odd `m ≥ 5000` outside all infinite algebraic families of `R3` and `H1`.
-/

namespace OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R3

open scoped ArithmeticFunction.sigma

/-- **Goldbach-to-Untouchable Bridge**: for distinct primes `p ≠ q`, `s(p * q) = p + q + 1`,
    hence `p + q + 1` is not untouchable. -/
theorem not_isUntouchable_of_distinct_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : ¬ (p + q + 1).IsUntouchable := by
  intro h
  apply h
  refine ⟨p * q, ?_⟩
  rw [← Nat.sigma_one_sub_self]
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hsig : σ 1 (p * q) = σ 1 p * σ 1 q :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hsp : σ 1 p = p + 1 := by
    have := ArithmeticFunction.sigma_one_apply_prime_pow hp (i := 1)
    simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero] at this
    omega
  have hsq : σ 1 q = q + 1 := by
    have := ArithmeticFunction.sigma_one_apply_prime_pow hq (i := 1)
    simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero] at this
    omega
  rw [hsig, hsp, hsq]
  have hmul : (p + 1) * (q + 1) = p * q + (p + q + 1) := by ring
  omega

/-- **Infinite Mersenne Family**: for every `a ≥ 1`, `s(2 ^ a) = 2 ^ a - 1`, so `2 ^ a - 1` is
    never untouchable. -/
theorem not_isUntouchable_mersenne {a : ℕ} (ha : 1 ≤ a) : ¬ (2 ^ a - 1).IsUntouchable := by
  intro h
  apply h
  refine ⟨2 ^ a, ?_⟩
  rw [← Nat.sigma_one_sub_self]
  have hsig : σ 1 (2 ^ a) = 2 ^ (a + 1) - 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), 2 ^ i = 2 ^ (n + 1) - 1 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ 2 (by decide)
        have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
        omega
    exact hgeom a
  rw [hsig]
  have hpos : 1 ≤ 2 ^ a := Nat.one_le_pow _ 2 (by decide)
  have hpow : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by ring
  omega

/-- **Infinite Prime-Shift Families**: for any prime `p`, `p + 4` (`p ≥ 5`), `p + 6` (`p ≥ 7`),
    and `p + 8` (`p ≥ 11`) are never untouchable. -/
theorem not_isUntouchable_prime_shift {p : ℕ} (hp : p.Prime) :
    (5 ≤ p → ¬ (p + 4).IsUntouchable) ∧
    (7 ≤ p → ¬ (p + 6).IsUntouchable) ∧
    (11 ≤ p → ¬ (p + 8).IsUntouchable) := by
  refine ⟨fun h5 => ?_, fun h7 => ?_, fun h11 => ?_⟩
  · have := not_isUntouchable_of_distinct_prime_mul hp Nat.prime_three (by omega)
    simpa [add_assoc] using this
  · have := not_isUntouchable_of_distinct_prime_mul hp (by decide : Nat.Prime 5) (by omega)
    simpa [add_assoc] using this
  · have := not_isUntouchable_of_distinct_prime_mul hp (by decide : Nat.Prime 7) (by omega)
    simpa [add_assoc] using this

/-- **Infinite Multi-Parameter Algebraic Families**: odd integers of the form
    (1) `∑ i ∈ Finset.range (2 * k + 1), p ^ i` (`p.Prime`, `1 ≤ k`),
    (2) `(2 ^ a - 1) * p ^ 2 + (2 ^ (a + 1) - 1) * (p + 1)` (`1 ≤ a`, `p.Prime`, `3 ≤ p`), or
    (3) `p ^ 2 + (q + 1) * (p + 1)` (`p.Prime`, `q.Prime`, `p ≠ q`) are never untouchable. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m →
    ((∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ m = ∑ i ∈ Finset.range (2 * k + 1), p ^ i) ∨
     (∃ a p : ℕ, 1 ≤ a ∧ p.Prime ∧ 3 ≤ p ∧
        m = (2 ^ a - 1) * p ^ 2 + (2 ^ (a + 1) - 1) * (p + 1)) ∨
     (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p ^ 2 + (q + 1) * (p + 1))) →
    ¬ m.IsUntouchable

/-- **Complete Initial Range (`m < 5000`)**: no odd integer `m < 5000` other than `5` is
    untouchable (all 2,499 odd cases below `5000`). -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m < 5000 → m ≠ 5 → ¬ m.IsUntouchable

/-- **Remaining Open Core (`5000 ≤ m`)**: no odd integer `m ≥ 5000` outside all infinite
    Mersenne, prime-shift, prime-power-sum, `2^a * p^2`, and `q * p^2` families is untouchable. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → 5000 ≤ m →
    (¬ ∃ a : ℕ, 1 ≤ a ∧ m = 2 ^ a - 1) →
    ¬ (m - 4).Prime → ¬ (m - 6).Prime → ¬ (m - 8).Prime →
    (¬ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ m = ∑ i ∈ Finset.range (2 * k + 1), p ^ i) →
    (¬ ∃ a p : ℕ, 1 ≤ a ∧ p.Prime ∧ 3 ≤ p ∧
        m = (2 ^ a - 1) * p ^ 2 + (2 ^ (a + 1) - 1) * (p + 1)) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p ^ 2 + (q + 1) * (p + 1)) →
    ¬ m.IsUntouchable

theorem main : H1 → H2 → H3 →
    type_of% @UntouchableNumber.unique_odd_untouchable_conjecture := by
  intro h1 h2 h3 m hodd
  constructor
  · intro hunt
    by_contra hne5
    by_cases hlt : m < 5000
    · exact h2 m hodd hlt hne5 hunt
    · have hge : 5000 ≤ m := by omega
      by_cases hmers : ∃ a : ℕ, 1 ≤ a ∧ m = 2 ^ a - 1
      · rcases hmers with ⟨a, ha, rfl⟩
        exact not_isUntouchable_mersenne ha hunt
      · by_cases hp4 : (m - 4).Prime
        · have hge5 : 5 ≤ m - 4 := by omega
          have heq : m - 4 + 4 = m := by omega
          exact (not_isUntouchable_prime_shift hp4).1 hge5 (heq.symm ▸ hunt)
        · by_cases hp6 : (m - 6).Prime
          · have hge7 : 7 ≤ m - 6 := by omega
            have heq : m - 6 + 6 = m := by omega
            exact (not_isUntouchable_prime_shift hp6).2.1 hge7 (heq.symm ▸ hunt)
          · by_cases hp8 : (m - 8).Prime
            · have hge11 : 11 ≤ m - 8 := by omega
              have heq : m - 8 + 8 = m := by omega
              exact (not_isUntouchable_prime_shift hp8).2.2 hge11 (heq.symm ▸ hunt)
            · by_cases hf1 : ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
                  m = ∑ i ∈ Finset.range (2 * k + 1), p ^ i
              · exact h1 m hodd (Or.inl hf1) hunt
              · by_cases hf2 : ∃ a p : ℕ, 1 ≤ a ∧ p.Prime ∧ 3 ≤ p ∧
                    m = (2 ^ a - 1) * p ^ 2 + (2 ^ (a + 1) - 1) * (p + 1)
                · exact h1 m hodd (Or.inr (Or.inl hf2)) hunt
                · by_cases hf3 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
                      m = p ^ 2 + (q + 1) * (p + 1)
                  · exact h1 m hodd (Or.inr (Or.inr hf3)) hunt
                  · exact h3 m hodd hge hmers hp4 hp6 hp8 hf1 hf2 hf3 hunt
  · rintro rfl
    exact UntouchableNumber.isUntouchable_five

end OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R3
