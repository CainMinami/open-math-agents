import OMAStatements.S_oeis_a248597_c2

/-!
# A248597 by fixing a denominator and excluding earlier quotient candidates

Source: https://oeis.org/A248597 (Pierre CAMI)
Source: https://oeis.org/A248595 and https://oeis.org/A248596
Credit: @thatoneguy006
Statement: @eltociear

For a given signed difference m, choose a prime r above its magnitude.
Keep p and rp+m eligible for primality. Exclude each earlier candidate
sp+u by assigning it its own large prime divisor. The determinant
sm-ru is nonzero for each excluded pair, since r is prime, does not
divide m, and the pair (r,m) itself is omitted. The CRT can therefore
force compositeness without forcing either desired form to vanish
modulo one of the assigned primes. A large positive translate of the
progression makes all forced divisors proper.

Only the last step calls for simultaneous primes. It is an open
two-form case of Dickson's conjecture.
-/

namespace OMA.R_oeis_a248597_c2_R1

open OMA.S_oeis_a248597_c2

/-- A finite exclusion criterion for both separate minima. -/
def H1 : Prop :=
  ∀ p r g : ℕ, p.Prime → r.Prime → 0 < g → g < r → r < p → (p*r + g).Prime →
    (∀ s u : ℕ, s.Prime → s ≤ r → 0 < u → u < s → (s < r ∨ u < g) →
      ¬ (p*s + u).Prime) →
    gapAt (Nat.count Nat.Prime p) g

/-- The CRT progression. Its two constant terms are units modulo the step. -/
def H2 : Prop :=
  ∀ m : ℤ, m ≠ 0 → ∀ r : ℕ, r.Prime → m.natAbs < r →
    ∃ a b d : ℕ, 0 < a ∧ (d : ℤ) - b*r = m ∧ a.Coprime (b*d) ∧ r.Coprime d ∧
      ∀ t s u : ℕ, s.Prime → s ≤ r → 0 < u → u < s → (s < r ∨ (u : ℤ) < m) →
        ¬ ((a*t + b)*s + u).Prime

/-- Local admissibility using parity at two and at most two bad classes
at each odd prime, with the constant cases separated by coprimality. -/
def H3 : Prop :=
  ∀ r a b d : ℕ, r.Prime → 2 < r → a.Coprime (b*d) → r.Coprime d →
    Even ((d : ℤ) - b*r) →
    ∀ l : ℕ, l.Prime → ∃ t : ℕ, ¬ l ∣ (a*t + b)*(a*r*t + d)

/-- Two positive slopes and no fixed prime divisor. -/
def H4 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < c →
    (∀ l : ℕ, l.Prime → ∃ t : ℕ, ¬ l ∣ (a*t + b)*(c*t + d)) →
    ∀ B : ℕ, ∃ t : ℕ, B < t ∧ (a*t + b).Prime ∧ (c*t + d).Prime

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a248597_c2.main := by
  intro minima progression admissiblePair dickson
  have supply (m : ℤ) (hm : m ≠ 0) (he : Even m) (B : ℕ) :
      ∃ p q r : ℕ, B < p ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ m.natAbs < r ∧ r < p ∧
        (q : ℤ) - p*r = m ∧
        ∀ s u : ℕ, s.Prime → s ≤ r → 0 < u → u < s → (s < r ∨ (u : ℤ) < m) →
          ¬ (p*s + u).Prime := by
    obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (m.natAbs + 3)
    obtain ⟨a, b, d, ha, hd, hunit, hrd, block⟩ := progression m hm r hrp (by omega)
    have localTest := admissiblePair r a b d hrp (by omega) hunit hrd (hd.symm ▸ he)
    obtain ⟨t, ht, hp, hq⟩ :=
      dickson a b (a*r) d ha (Nat.mul_pos ha hrp.pos) localTest (B + r)
    have hgrow : t ≤ a*t := by simpa using Nat.mul_le_mul_right t ha
    refine ⟨a*t + b, a*r*t + d, r, by omega, hp, hq, hrp, by omega, by omega,
      ?_, block t⟩
    push_cast
    rw [← hd]
    ring
  constructor
  · intro g hg he
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨p, q, r, hN, hp, hq, hr, hl, hrp, hgap, block⟩ :=
      supply g (by omega) (by exact_mod_cast he) (Nat.nth Nat.Prime N)
    have eq : q = p*r + g := by
      exact_mod_cast sub_eq_iff_eq_add'.mp hgap
    refine ⟨Nat.count Nat.Prime p, ?_, ?_⟩
    · apply minima p r g hp hr hg (by omega) hrp (eq ▸ hq)
      intro s u hs hs' hu hu' h
      exact block s u hs hs' hu hu' (by omega)
    · apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
      rwa [Nat.nth_count hp]
  · intro m hm he
    apply Set.Infinite.of_image (fun t : ℕ × ℕ × ℕ => t.2.1)
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨p, q, r, hB, hp, hq, hr, _, _, hgap, _⟩ := supply m hm he B
    exact ⟨p, ⟨(q, p, r), ⟨hq, hp, hr, hgap⟩, rfl⟩, hB⟩

end OMA.R_oeis_a248597_c2_R1
