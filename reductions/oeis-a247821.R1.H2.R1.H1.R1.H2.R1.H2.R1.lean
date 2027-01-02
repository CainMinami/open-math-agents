import OMAReductions.R_oeis_a247821_R1_H2_R1_H1_R1_H2_R1

/-!
For σ(m) = r² with m not a prime power there are exactly two
prime-power factors. Their divisor sums give the same repunit prime.
The modulus three condition forces both lengths to be 5 modulo 6,
and a square congruence excludes the shorter length 5.
-/

namespace OMA.R_oeis_a247821_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Finset ArithmeticFunction

/-- Prime-square splitting, including the opposite ordering of lengths. -/
def H1 : Prop := ∀ m r : ℕ, Odd m → 1 < m → ¬ IsPrimePow m → r.Prime →
    sigma 1 m = r ^ 2 →
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p < q ∧
      a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ b < a ∧
      (∑ i ∈ range a, p^i) = r ∧ (∑ i ∈ range b, q^i) = r

/-- Local restrictions and exclusion of the entire five-digit case. -/
def H2 : Prop := ∀ p q a b r : ℕ, p.Prime → q.Prime → p < q →
    a.Prime → b.Prime → Odd a → Odd b → b < a → ¬ 3 ∣ r - 1 →
    (∑ i ∈ range a, p^i) = r → (∑ i ∈ range b, q^i) = r →
    p % 3 = 1 ∧ q % 3 = 1 ∧ a % 6 = 5 ∧ b % 6 = 5 ∧ 11 ≤ b

/-- The remaining collision has two different prime bases congruent to one
modulo six and two different prime lengths congruent to five modulo six. -/
def H3 : Prop := ∀ p q a b : ℕ, p.Prime → q.Prime → p < q → p % 6 = 1 → q % 6 = 1 →
    a.Prime → b.Prime → 11 ≤ b → b < a → a % 6 = 5 → b % 6 = 5 →
    let r := ∑ i ∈ range a, p^i
    r.Prime → (∑ i ∈ range b, q^i) = r → ¬ (r^2+r+1).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a247821_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro split localtest residual m r _ ho hm hn hr _ hs _ ht hprime
  obtain ⟨p,q,a,b,hp,hq,hpo,hqo,hpq,ha,hb,hao,hbo,hba,e,f⟩ :=
    split m r ho hm hn hr hs
  obtain ⟨h3p,h3q,h6a,h6b,hb'⟩ := localtest p q a b r hp hq hpq ha hb hao hbo hba ht e f
  have op := Nat.odd_iff.mp hpo
  have oq := Nat.odd_iff.mp hqo
  have h := residual p q a b hp hq hpq (by omega) (by omega) ha hb hb' hba h6a h6b
  dsimp only at h
  rw [e] at h
  apply h hr f
  rw [sigma_one_apply_prime_pow hr, show (∑ i ∈ range (2+1), r^i) = r^2+r+1 by
    simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one]
    ring] at hprime
  exact hprime

end OMA.R_oeis_a247821_R1_H2_R1_H1_R1_H2_R1_H2_R1
