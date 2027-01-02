import OMAReductions.R_oeis_a258778_R1
import Mathlib

/-!
# The searched range by residue classes modulo 30

A prime above 5 lies in one of eight classes modulo 30. On a fixed class
p = 30t+a the value r(p-r)+1 is linear in t for each r, so a sieve over t
with one table of roots per r settles whole blocks at once. Multipliers r
with a forced factor 2, 3 or 5 on the class can be left out from the start.
This makes the classes independent tasks, taken here in four pairs.

Primes up to 10007 are proved below. If gcd(1008!, r(p-r)+1) = 1 and the
value is less than 1009^2, then it has no prime factor at most 1008 and
is prime. Primes up to 100 use explicit multipliers.
-/

namespace OMA.R_oeis_a258778_R1_H1_R1

private lemma prime_of_gcd {L : ℕ} (h1 : 1 < L) (h2 : L < 1018081)
    (hg : Nat.gcd (Nat.factorial 1008) L = 1) : L.Prime := by
  by_contra hn
  have hq := Nat.minFac_prime (show L ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < L by omega) hn
  have hlt : L.minFac ≤ 1008 := by
    by_contra! hc
    have hc' : 1009 ≤ L.minFac := hc
    have := Nat.mul_le_mul hc' hc'
    rw [sq] at hsq
    omega
  have hd := Nat.dvd_gcd ((hq.dvd_factorial).2 hlt) (Nat.minFac_dvd L)
  rw [hg] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma table : ∀ a < 101, ∀ b < 100,
    (decide (100*a+b < 101) || decide (10007 < 100*a+b) ||
      decide (Nat.gcd (100*a+b) (Nat.factorial 100) ≠ 1) ||
      (List.range 61).any fun r => decide (2 ≤ r) && decide (2*r < 100*a+b) &&
        decide (r*(100*a+b-r)+1 < 1018081) &&
        decide (Nat.gcd (Nat.factorial 1008) (r*(100*a+b-r)+1) = 1)) = true := by
  decide +kernel

private lemma middle {p : ℕ} (hp : p.Prime) (h1 : 101 ≤ p) (h2 : p ≤ 10007) :
    ∃ r : ℕ, 2 ≤ r ∧ 2 * r < p ∧ (r * (p - r) + 1).Prime := by
  have hg : Nat.gcd p (Nat.factorial 100) = 1 := by
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => ?_
    have := (hp.dvd_factorial).1 hd
    omega
  have he : 100*(p/100)+p%100 = p := Nat.div_add_mod p 100
  have ht := table (p/100) (by omega) (p%100) (Nat.mod_lt _ (by decide))
  rw [he] at ht
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ht
  rcases ht with ((ht|ht)|ht)|⟨r,-,⟨⟨hr,hrp⟩,hL⟩,hgr⟩
  · omega
  · omega
  · exact absurd hg ht
  have : 0 < r*(p-r) := Nat.mul_pos (by omega) (by omega)
  exact ⟨r,hr,hrp,prime_of_gcd (by omega) hL hgr⟩

private lemma tiny {p : ℕ} (hp : p.Prime) (h1 : 5 ≤ p) (h2 : p ≤ 100) :
    ∃ r : ℕ, 2 ≤ r ∧ 2 * r < p ∧ (r * (p - r) + 1).Prime := by
  have h : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 := by
    interval_cases p <;> first
      | omega
      | exact absurd hp (by norm_num)
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩

private lemma classes {p : ℕ} (hp : p.Prime) (h : 10007 < p) :
    (p%30 = 1 ∨ p%30 = 7) ∨ (p%30 = 11 ∨ p%30 = 13) ∨
      (p%30 = 17 ∨ p%30 = 19) ∨ (p%30 = 23 ∨ p%30 = 29) := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with e|e <;> omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 hd with e|e <;> omega
  have h5 : ¬ 5 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 5 hd with e|e <;> omega
  have hm : p%30 < 30 := Nat.mod_lt _ (by decide)
  have e2 : p%30%2 ≠ 0 := by omega
  have e3 : p%30%3 ≠ 0 := by omega
  have e5 : p%30%5 ≠ 0 := by omega
  generalize p%30 = m at hm e2 e3 e5 ⊢
  clear h2 h3 h5 h hp
  interval_cases m <;> omega

/-- Primes congruent to 1 or 7 modulo 30. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 10007 < p → p ≤ 10 ^ 8 →
  (p % 30 = 1 ∨ p % 30 = 7) →
  ∃ r : ℕ, 2 ≤ r ∧ 2 * r < p ∧ (r * (p - r) + 1).Prime

/-- Primes congruent to 11 or 13 modulo 30. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 10007 < p → p ≤ 10 ^ 8 →
  (p % 30 = 11 ∨ p % 30 = 13) →
  ∃ r : ℕ, 2 ≤ r ∧ 2 * r < p ∧ (r * (p - r) + 1).Prime

/-- Primes congruent to 17 or 19 modulo 30. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 10007 < p → p ≤ 10 ^ 8 →
  (p % 30 = 17 ∨ p % 30 = 19) →
  ∃ r : ℕ, 2 ≤ r ∧ 2 * r < p ∧ (r * (p - r) + 1).Prime

/-- Primes congruent to 23 or 29 modulo 30. -/
def H4 : Prop := ∀ p : ℕ, p.Prime → 10007 < p → p ≤ 10 ^ 8 →
  (p % 30 = 23 ∨ p % 30 = 29) →
  ∃ r : ℕ, 2 ≤ r ∧ 2 * r < p ∧ (r * (p - r) + 1).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a258778_R1.H1 := by
  intro h1 h2 h3 h4 p hp hlo hhi
  rcases Nat.lt_or_ge 10007 p with h|h
  · rcases classes hp h with hc|hc|hc|hc
    · exact h1 p hp h hhi hc
    · exact h2 p hp h hhi hc
    · exact h3 p hp h hhi hc
    · exact h4 p hp h hhi hc
  · rcases Nat.lt_or_ge 100 p with h'|h'
    · exact middle hp h' h
    · exact tiny hp hlo h'

end OMA.R_oeis_a258778_R1_H1_R1
