import OMAReductions.R_arxiv_2012_06160_R1_H2_R1_H3_R1

-- Source: https://arxiv.org/abs/2012.06160, Conjecture 4.4.
-- Credit: @faddat for the statement, @cngilliland for the integral
-- constraints and @Gonhog-Creator for the exponent-nine branch.

namespace OMA.R_arxiv_2012_06160_R1_H2_R1_H3_R1_H1_R1

/-- Modulo seven the ninth powers reduce to cubes. The alternating
numerator then factors into the three differences and the signed sum. -/
private theorem seven (a b c : ZMod 7)
    (h : (a-b)*c^9 = (b+c)*a^9 - (a+c)*b^9) :
    (a-b)*(a+c)*(b+c)*(a+b-c) = 0 := by
  have cube : ∀ x : ZMod 7, x^9 = x^3 := by decide +kernel
  rw [cube, cube, cube] at h
  linear_combination -h

/- For nonzero coordinates the ninth powers are inverses modulo eleven.
The finite check also covers zeros, where the signed sum can vanish
without a collision. -/
set_option maxHeartbeats 1600000 in
private theorem eleven : ∀ a b c : ZMod 11,
    (a-b)*c^9 = (b+c)*a^9 - (a+c)*b^9 →
    (a-b)*(a+c)*(b+c) = 0 ∨ a*b*c = 0 ∧ a+b-c = 0 := by
  decide +kernel

/-- Two of a, b and -c coincide modulo eleven. -/
def H1 : Prop := ∀ (a b c : ℤ), IsCoprime a b →
    0 < b → b < a → a < c → (3:ℤ) ∣ a*b*c ∧ (9:ℤ) ∣ a+b-c →
    2*(c-a) < b → c^8 < 18*a^8 → (2*b ≤ a → 7*(c-a) < 4*b) →
    Even c → Odd a → Odd b →
    (∃ u v : ℤ, Odd u ∧ Odd v ∧ c*u = 4*(a+b)*v) →
    7 ∣ (a-b)*(a+c)*(b+c)*(a+b-c) →
    11 ∣ (a-b)*(a+c)*(b+c) →
    (a-b)*c^9 ≠ (b+c)*a^9 - (a+c)*b^9

/-- Without such a collision one coordinate vanishes modulo eleven
and the signed sum is a multiple of ninety-nine. -/
def H2 : Prop := ∀ (a b c : ℤ), IsCoprime a b →
    0 < b → b < a → a < c → (3:ℤ) ∣ a*b*c ∧ (9:ℤ) ∣ a+b-c →
    2*(c-a) < b → c^8 < 18*a^8 → (2*b ≤ a → 7*(c-a) < 4*b) →
    Even c → Odd a → Odd b →
    (∃ u v : ℤ, Odd u ∧ Odd v ∧ c*u = 4*(a+b)*v) →
    7 ∣ (a-b)*(a+c)*(b+c)*(a+b-c) →
    ¬ 11 ∣ (a-b)*(a+c)*(b+c) → 33 ∣ a*b*c → 99 ∣ a+b-c →
    (a-b)*c^9 ≠ (b+c)*a^9 - (a+c)*b^9

theorem main : H1 → H2 → OMA.R_arxiv_2012_06160_R1_H2_R1_H3_R1.H1 := by
  intro h₁ h₂ a b c cop hb hba hac hdiv hgap hpow hlt he ho ho' huv bad
  change (a-b)*c^9 = (b+c)*a^9 - (a+c)*b^9 at bad
  have h7 : (7 : ℤ) ∣ (a-b)*(a+c)*(b+c)*(a+b-c) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    apply seven
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow] using
      congrArg (fun x : ℤ => (x : ZMod 7)) bad
  have h11 : (11 : ℤ) ∣ (a-b)*(a+c)*(b+c) ∨ 11 ∣ a*b*c ∧ 11 ∣ a+b-c := by
    have e := eleven (a : ZMod 11) b c (by
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow] using
        congrArg (fun x : ℤ => (x : ZMod 11)) bad)
    have lift (x : ℤ) : (11 : ℤ) ∣ x ↔ (x : ZMod 11) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd x 11).symm
    rw [lift, lift, lift]
    push_cast
    exact e
  by_cases col : (11 : ℤ) ∣ (a-b)*(a+c)*(b+c)
  · exact h₁ a b c cop hb hba hac hdiv hgap hpow hlt he ho ho' huv h7 col bad
  · obtain ⟨prod, total⟩ := h11.resolve_left col
    obtain ⟨h3, h9⟩ := hdiv
    exact h₂ a b c cop hb hba hac ⟨h3, h9⟩ hgap hpow hlt he ho ho' huv h7 col
      (by omega) (by omega) bad

end OMA.R_arxiv_2012_06160_R1_H2_R1_H3_R1_H1_R1
