import OMAStatements.S_oeis_a333819

-- Credit: @mattbromage
namespace OMA.R_oeis_a333819_R1

/-- A positive argument realizing twice any given totient. -/
def H1 : Prop := ∀ a : ℕ, 0 < a → ∃ b : ℕ, 0 < b ∧ b.totient = 2 * a.totient

/-- Only odd indices outside both elementary families need an independent argument. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p + 2 ^ k = 2 * n + 1) →
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ q.totient + r.totient = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a333819.main := by
  intro dbl oddCase n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨m, rfl⟩ := he
      obtain ⟨a, b, ha, hb, hab⟩ := ih m (by omega) (by omega)
      obtain ⟨q, hq, hqa⟩ := dbl a ha
      obtain ⟨r, hr, hrb⟩ := dbl b hb
      exact ⟨q, r, hq, hr, by omega⟩
    apply Classical.byContradiction
    intro bad
    apply bad
    apply oddCase n hn ho
    · rintro ⟨p, q, hp, hq, e⟩
      apply bad
      refine ⟨p, q, hp.pos, hq.pos, ?_⟩
      rw [Nat.totient_prime hp, Nat.totient_prime hq]
      have := hp.pos
      have := hq.pos
      omega
    · rintro ⟨p, k, hp, e⟩
      apply bad
      refine ⟨p, 2 ^ (k + 1), hp.pos, by positivity, ?_⟩
      rw [Nat.totient_prime hp, Nat.totient_prime_pow_succ Nat.prime_two, show (2 : ℕ) - 1 = 1 from rfl, mul_one]
      have := hp.pos
      omega

end OMA.R_oeis_a333819_R1
